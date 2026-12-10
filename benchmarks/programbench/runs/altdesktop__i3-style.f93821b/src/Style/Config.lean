import Style.Types
namespace Style.Config
open Style.Types

private def get (xs : Fields) (k : String) : Option String :=
  (xs.find? (fun p => p.1 == k)).map Prod.snd

-- Keep insertion order; if a key occurs twice the last value wins.
private def put (k v : String) : Fields → Fields
  | [] => [(k, v)]
  | p :: ps => if p.1 == k then (k, v) :: ps else p :: put k v ps

private def palette (xs : Fields) : Fields :=
  xs.foldl (fun acc (k, value) =>
    let v := value.trimAsciiStart.toString
    if !k.isEmpty && k.toList.all (fun c => c.isAlphanum || c == '_' || c == '-') &&
       !v.trimAscii.isEmpty && !v.contains '\n' && !v.contains '\r' && !v.endsWith "\\" then
      put k v acc
    else acc) []

-- Each word keeps its leading whitespace. An empty final word is trailing space.
private def lex (s : String) : List (String × String) :=
  let pair (a b : List Char) := (String.ofList a.reverse, String.ofList b.reverse)
  let rec go (cs ws w : List Char) (acc : List (String × String)) :=
    match cs with
    | [] => (if ws.isEmpty && w.isEmpty then acc else pair ws w :: acc).reverse
    | c :: tail =>
      if c.isWhitespace then
        if w.isEmpty then go tail (c :: ws) [] acc
        else go tail [c] [] (pair ws w :: acc)
      else go tail ws (c :: w) acc
  go s.toList [] [] []

private def hexColor (s : String) : Bool :=
  s.startsWith "#" && [4, 5, 7, 9].contains s.length &&
    s.toList.tail.all (fun c => "0123456789abcdefABCDEF".toList.contains c)

private structure Row where
  raw : String
  eol : String
  pad : String
  key : String
  gap : String
  vals : List String
  suffix : String

private def row (raw eol logical : String) : Row := Id.run do
  let ts := lex logical
  let (pad, k) := ts.headD ("", "")
  let headLine := k == "bar" || k == "colors" || k.startsWith "bar{" ||
                  k.startsWith "colors{" || k == "}" || k == "mode"
  let isVal := fun (p : String × String) => !p.2.isEmpty &&
    (!p.2.startsWith "#" || (!headLine && hexColor p.2))
  let vs := ts.tail.takeWhile isVal
  let suffix := String.join ((ts.tail.dropWhile isVal).map (fun p => p.1 ++ p.2))
  return ⟨raw, eol, pad, k, (vs.headD (" ", "")).1, vs.map Prod.snd, suffix⟩

private inductive Block | bar | colors | other deriving BEq
private inductive Event
  | bar (compact : Bool) | colors (compact : Bool) | endBar | endColors
  | client (key : String) | field | binding | other

-- some true denotes an empty block with its closing brace on the same line.
private def opening (name : String) (r : Row) : Option Bool :=
  if !r.key.startsWith name then none else
  let xs := if r.key == name then r.vals else (r.key.drop name.length).toString :: r.vals
  match xs with
  | ["{"] => some false
  | ["{}"] | ["{", "}"] => some true
  | _ => none

private def classify (bs : List Block) (r : Row) : List Block × Event :=
  if r.key.isEmpty || r.key.startsWith "#" then (bs, .other)
  else if r.key == "}" && r.vals.isEmpty then
    match bs with
    | .bar :: rest => (rest, .endBar)
    | .colors :: rest => (rest, .endColors)
    | _ => (bs.tail, .other)
  else if let some compact := opening "bar" r then
    let real := bs.isEmpty
    (if compact then bs else (if real then .bar else .other) :: bs,
     if real then .bar compact else .other)
  else if let some compact := opening "colors" r then
    let real := bs == [.bar]
    (if compact then bs else (if real then .colors else .other) :: bs,
     if real then .colors compact else .other)
  else if r.key == "set" then (bs, if bs.isEmpty then .binding else .other)
  else if r.key == "include" || r.key == "set_from_resource" then (bs, .other)
  else if (r.vals.getLast? == some "{" || r.key == "{") &&
          !(["exec", "exec_always", "status_command", "for_window", "bindsym", "bindcode"].contains r.key) then
    (.other :: bs, .other)
  else if bs.isEmpty && r.key.startsWith "client." && r.key.length > 7 then
    (bs, .client (r.key.drop 7).toString)
  else (bs, if bs == [.colors, .bar] then .field else .other)

-- Walk logical directives, retaining their original physical text including line endings.
private def walk {α : Type} (cfg : String) (init : α) (step : α → Event → Row → α) : α × Bool :=
  let rec go (xs : List String) (bs : List Block) (phys logi : List String) (a : α) :=
    match xs with
    | [] => (a, bs.isEmpty)
    | x :: tail =>
      if x.isEmpty && tail.isEmpty && phys.isEmpty then (a, bs.isEmpty) else
      let cr := !tail.isEmpty && x.endsWith "\r"
      let e := if tail.isEmpty then "" else if cr then "\r\n" else "\n"
      let s := if cr then (x.dropEnd 1).toString else x
      let phys := (s ++ e) :: phys
      if !tail.isEmpty && s.endsWith "\\" then
        go tail bs phys ((s.dropEnd 1).toString :: logi) a
      else
        let r := row (String.join phys.reverse) e (String.join (s :: logi).reverse)
        let (ctx, tag) := classify bs r
        go tail ctx [] [] (step a tag r)
  go (cfg.splitOn "\n") [] [] [] init

private def entries (xs : Fields) (pad pre nl : String) : String :=
  String.join (xs.map (fun (k, v) => pad ++ pre ++ k ++ " " ++ v ++ nl))

private def colorBlock (xs : Fields) (pad nl : String) : String :=
  pad ++ "colors {" ++ nl ++ entries xs (pad ++ "  ") "" nl ++ pad ++ "}" ++ nl

private def patched (r : Row) (v : Option String) : String :=
  match v with
  | none => r.raw
  | some s => if " ".intercalate r.vals == s.trimAsciiEnd.toString then r.raw else
      r.pad ++ r.key ++ r.gap ++ s ++ r.suffix ++ r.eol

private structure Edit where
  chunks : List String := []
  clients : Fields := []
  bars : Fields := []
  barPad : String := ""
  fieldPad : String := ""
  sawBar : Bool := false
  hasColors : Bool := false

private def emit (s : Edit) (t : String) : Edit := { s with chunks := t :: s.chunks }

private def edit (c b : Fields) (nl : String) (s : Edit) (ev : Event) (r : Row) : Edit :=
  let e := if r.eol.isEmpty then nl else r.eol
  let wrap := fun (k body : String) => r.pad ++ k ++ " {" ++ r.suffix ++ e ++ body ++ r.pad ++ "}" ++ r.eol
  match ev with
  | .bar compact =>
    let pad := r.pad ++ "  "
    emit { s with sawBar := true, hasColors := false, barPad := pad }
      (if compact && !b.isEmpty then wrap "bar" (colorBlock b pad e) else r.raw)
  | .colors compact =>
    let pad := r.pad ++ "  "
    emit { s with hasColors := true, bars := b, fieldPad := pad }
      (if compact && !b.isEmpty then wrap "colors" (entries b pad "" e) else r.raw)
  | .endBar => emit s ((if s.hasColors || b.isEmpty then "" else colorBlock b s.barPad e) ++ r.raw)
  | .endColors => emit s (entries s.bars s.fieldPad "" e ++ r.raw)
  | .client k => emit { s with clients := s.clients.filter (fun p => p.1 != k) } (patched r (get c k))
  | .field => emit { s with bars := s.bars.filter (fun p => p.1 != r.key), fieldPad := r.pad }
                (patched r (get b r.key))
  | _ => emit s r.raw

def applyTheme (cfg : String) (th : Theme) : String := Id.run do
  let c := palette th.client
  let b := palette th.bar
  if c.isEmpty && b.isEmpty then return cfg
  let nl := if cfg.contains "\r\n" then "\r\n" else "\n"
  let (s, atRoot) := walk cfg { clients := c : Edit } (edit c b nl)
  let base := String.join s.chunks.reverse
  let newBar := !s.sawBar && !b.isEmpty
  if !atRoot || (!newBar && s.clients.isEmpty) then return base
  let sep := if base.isEmpty || base.endsWith "\n" then "" else nl
  let gap := if (s.chunks.headD "").trimAscii.isEmpty then "" else nl
  let block := if newBar then gap ++ "bar {" ++ nl ++ colorBlock b "  " nl ++ "}" ++ nl else ""
  return base ++ sep ++ block ++ entries s.clients "" "client." nl

private structure Extract where
  th : Theme := {}
  vars : Fields := []
  seenColors : Bool := false
  readColors : Bool := false

private def extract (s : Extract) (ev : Event) (r : Row) : Extract :=
  let val := fun (xs : List String) => " ".intercalate (xs.map (fun x => (get s.vars x).getD x))
  match ev with
  | .binding =>
    match r.vals with
    | k :: v :: vs => if k.startsWith "$" then { s with vars := put k (val (v :: vs)) s.vars } else s
    | _ => s
  | .colors compact => { s with seenColors := true, readColors := !s.seenColors && !compact }
  | .endColors => { s with readColors := false }
  | .field => if s.readColors && !r.vals.isEmpty then
      { s with th.bar := put r.key (val r.vals) s.th.bar } else s
  | .client k => if r.vals.isEmpty then s else { s with th.client := put k (val r.vals) s.th.client }
  | _ => s

def extractTheme (cfg : String) : Theme := (walk cfg {} extract).1.th

end Style.Config
