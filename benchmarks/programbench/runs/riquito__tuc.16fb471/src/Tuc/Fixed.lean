import Tuc.Types
namespace Tuc.Fixed
open Tuc.Types

abbrev Chunk := B

inductive Status where
  | live
  | failed (message : String)
  | stopped
  deriving Inhabited

structure Plan where
  pieces : List Piece
  limit : Nat
  deriving Inhabited

-- The carried instruction list is a shared suffix of the static plan.
-- pos is zero-based and saturates one field beyond its last finite
-- endpoint. Neither a long field nor a run of delimiters grows the cursor.
structure Cursor (p : Plan) where
  todo : {ps : List Piece // ps.IsSuffix p.pieces} := ⟨p.pieces, [], rfl⟩
  pos : Fin (p.limit + 1) := ⟨0, Nat.zero_lt_succ _⟩
  recordOpen : Bool := false
  -- The bound has consumed data, or has entered a non-first field.
  pieceOpen : Bool := false
  -- A delimiter has closed this field. It opens the next field only
  -- if another input byte arrives (even if that byte is a terminator).
  pendingSep : Bool := false
  status : Status := .live
  deriving Inhabited

structure State where
  plan : Plan
  cursor : Cursor plan
  deriving Inhabited

private def lower (b : Bound) : Nat := (b.lo.getD 1).toNat

private def upperLimit (ps : List Piece) : Nat :=
  ps.foldl (fun m p => match p with
    | .lit _ => m
    | .field b => max (max m (lower b)) ((b.hi.getD 0).toNat)) 1

private def forward (prev : Option Bound) : List Piece → Bool
  | [] => true
  | .lit _ :: ps => forward prev ps
  | .field b :: ps =>
    let lo := lower b
    let ok := lo != 0 && (b.hi.all (fun h => h >= Int.ofNat lo)) &&
      prev.all (fun a => a.hi.any (fun h => h ≤ Int.ofNat lo) &&
        !(lower a == lo && a.hi == b.hi))
    if ok then forward (some b) ps else false

private def initialStatus (cfg : Config) : Status :=
  if cfg.mode != .fields || cfg.regex.isSome || cfg.delim.length != 1 ||
      cfg.replaceDelim.any (fun bs => bs.length != 1) || cfg.trimL || cfg.trimR ||
      cfg.greedy || cfg.compress || cfg.onlyDelim || cfg.complement || cfg.json then
    .failed "tuc: runtime error. StreamOpt supports solely forward fields, join and single-character delimiters\n"
  else if !forward none cfg.pieces then
    .failed "tuc: runtime error. Bounds cannot be converted to ForwardBounds\n"
  else .live

private def whole (p : Plan) : {ps : List Piece // ps.IsSuffix p.pieces} :=
  ⟨p.pieces, [], rfl⟩

def start (cfg : Config) : State :=
  let p : Plan := ⟨cfg.pieces, upperLimit cfg.pieces⟩
  ⟨p, { todo := whole p, pos := ⟨0, Nat.zero_lt_succ _⟩, status := initialStatus cfg }⟩

private def put (rev bs : B) : B := bs.foldl (fun acc x => x :: acc) rev

private theorem tailSuffix {x : Piece} {ps all : List Piece}
    (h : (x :: ps).IsSuffix all) : ps.IsSuffix all := by
  obtain ⟨pre, rfl⟩ := h
  exact ⟨pre ++ [x], by simp [List.append_assoc]⟩

private def literals {all : List Piece} : (ps : List Piece) → ps.IsSuffix all →
    B → {xs : List Piece // xs.IsSuffix all} × B
  | .lit bs :: ps, h, rev => literals ps (tailSuffix h) (put rev bs)
  | ps, h, rev => (⟨ps, h⟩, rev)

-- A terminator starts an empty record; an empty chunk or EOF does not.
private def beginRecord (s : Cursor p) (rev : B) : Cursor p × B :=
  if s.recordOpen then (s, rev)
  else
    let (ps, rev) := literals s.todo.val s.todo.property rev
    ({s with todo := ps, recordOpen := true}, rev)

private def completeField (s : Cursor p) (ps : List Piece) (h : ps.IsSuffix p.pieces)
    (rev : B) : Cursor p × B :=
  let (next, rev) := literals ps h rev
  -- If all that followed was trailing format text, retain its static
  -- suffix. A physical terminator skips it; bare EOF emits it again.
  let todo := if next.val.isEmpty then ⟨ps, h⟩ else next
  ({s with todo, pieceOpen := false}, rev)

private def covers (b : Bound) (n : Nat) : Bool :=
  lower b ≤ n && b.hi.all (fun h => n ≤ h.toNat)

private def enterPending (cfg : Config) (s : Cursor p) (rev : B) : Cursor p × B :=
  if !s.pendingSep then (s, rev)
  else
    let pos : Fin (p.limit + 1) :=
      ⟨min (s.pos.val + 1) p.limit, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    let t := {s with pendingSep := false, pos}
    let n := t.pos.val + 1
    match t.todo.val with
    | .field b :: _ =>
      if covers b n then
        -- Non-first fields have a leading delimiter, even empty ones.
        -- Internal separators are unconditional; the first separator
        -- of a selected range is included only with join/replacement.
        let showSep := n > lower b || cfg.join || cfg.replaceDelim.isSome
        let rev := if showSep then (cfg.replaceDelim.getD cfg.delim).headD 9 :: rev else rev
        ({t with pieceOpen := true}, rev)
      else (t, rev)
    | _ => (t, rev)

private def dataByte (s : Cursor p) (x : UInt8) (rev : B) : Cursor p × B :=
  match s.todo.val with
  | .field b :: _ =>
    if covers b (s.pos.val + 1) then ({s with pieceOpen := true}, x :: rev)
    else (s, rev)
  | _ => (s, rev)

private def delimiter (s : Cursor p) (rev : B) : Cursor p × B :=
  let t := {s with pendingSep := true}
  match h : t.todo.val with
  | .field b :: ps =>
    if t.pieceOpen && b.hi.any (fun (hi : Int) => hi.toNat == t.pos.val + 1) then
      completeField t ps (tailSuffix (h ▸ t.todo.property)) rev
    else (t, rev)
  | _ => (t, rev)

-- At the end of the record, drain only instructions that were not
-- completed by the scan. A fallback isn't a successful field hit and
-- has no join prefix. Never roll back a partially emitted range.
private def settle (cfg : Config) : List Piece → B → Status × B
  | [], rev => (.live, rev)
  | .lit bs :: ps, rev => settle cfg ps (put rev bs)
  | .field b :: ps, rev =>
    match b.fallback.orElse (fun _ => cfg.fallback) with
    | some bs => settle cfg ps (put rev bs)
    | none =>
      if b.hi.isNone then settle cfg ps rev
      else (.failed ("Error: Out of bounds: " ++ toString (lower b) ++ "\n"), rev)

private def terminator (cfg : Config) : UInt8 := if cfg.zero then 0 else 10

private def endRecord (cfg : Config) (s : Cursor p) (rev : B) (atEOF : Bool) : Cursor p × B :=
  let rest := match s.todo.val with
    | .field b :: ps =>
      if b.hi.isNone || (s.pieceOpen && b.hi.any (fun (h : Int) => h.toNat == s.pos.val + 1)) then
        ps
      else s.todo.val
    | .lit _ :: _ => if atEOF then s.todo.val else []
    | [] => []
  match settle cfg rest rev with
  | (.live, rev) =>
    ({s with pos := ⟨0, Nat.zero_lt_succ _⟩, todo := whole p, recordOpen := false,
             pieceOpen := false, pendingSep := false}, terminator cfg :: rev)
  | (status, rev) => ({s with status := status}, rev)

private def pack (s : Cursor p) (rev : B) : Cursor p × Result :=
  let out := rev.reverse
  match s.status with
  | .live => (s, {out})
  | .failed err => ({s with status := .stopped}, {out, err, code := 1})
  | .stopped => (s, {out, code := 1})

private def scan {p : Plan} (cfg : Config) : B → Cursor p → B → Cursor p × Result
  | [], s, rev => pack s rev
  | x :: xs, s, rev =>
    match s.status with
    | .live =>
      let (s, rev) := beginRecord s rev
      let (s, rev) := enterPending cfg s rev
      let (s, rev) :=
        if x == terminator cfg then endRecord cfg s rev false
        else if x == cfg.delim.headD 9 then delimiter s rev
        else dataByte s x rev
      scan cfg xs s rev
    | _ => pack s rev

def feed (cfg : Config) (s : State) (chunk : B) : State × Result :=
  let (t, r) := scan cfg chunk s.cursor []
  (⟨s.plan, t⟩, r)

theorem feed_plan (cfg : Config) (s : State) (chunk : B) :
    (feed cfg s chunk).1.plan = s.plan := by
  unfold feed
  cases scan cfg chunk s.cursor [] <;> rfl

theorem feed_bounds (cfg : Config) (s : State) (chunk : B) :
    let t := (feed cfg s chunk).1.cursor
    t.pos.val ≤ s.plan.limit ∧ t.todo.val.IsSuffix s.plan.pieces := by
  unfold feed
  cases scan cfg chunk s.cursor [] with
  | mk t _ => exact ⟨Nat.le_of_lt_succ t.pos.isLt, t.todo.property⟩

def finish (cfg : Config) (state : State) : Result :=
  let s := state.cursor
  match s.status with
  | .live =>
    if s.recordOpen then
      let (s, rev) := endRecord cfg s [] true
      (pack s rev).2
    else {}
  | _ => (pack s []).2

end Tuc.Fixed
