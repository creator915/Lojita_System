import Spin.Types
namespace Spin.TomlBase

open Spin.Types

structure Loc where
  lo : Nat
  hi : Nat
  deriving Inhabited

structure Diag extends Loc where
  msg : String
  related : Option Loc := none
  deriving Inhabited

abbrev Result := Except Diag

def failAt {α : Type} (lo hi : Nat) (msg : String) : Result α :=
  .error ⟨⟨lo, hi⟩, msg, none⟩

def bad {α : Type} (p : Loc) (msg : String) : Result α := failAt p.lo p.hi msg

def spaces (n : Nat) := String.ofList (List.replicate n ' ')

def wrapAux (w : Nat) : Nat → List Char → List String
  | 0, cs => [String.ofList cs]
  | n+1, cs =>
    if cs.length ≤ w then [(String.ofList cs).trimAsciiEnd.toString]
    else
      let front := cs.take w
      let spacesEnd := front.reverse.takeWhile (· != ' ')
      let split := if cs[w]? == some ' ' || spacesEnd.length == w then w else w - spacesEnd.length
      let a := (String.ofList (front.take split)).trimAsciiEnd.toString
      let rest := (cs.drop split).dropWhile (· == ' ')
      if a.isEmpty then wrapAux w n rest else a :: wrapAux w n rest

def wrapped (s : String) : List String :=
  let cs := s.toList
  wrapAux 74 (cs.length+1) cs

def renderErr (s : Chars) (e : Diag) : String :=
  let ls := ((String.ofList s.toList).splitOn "\n")
  let before := sub s 0 e.lo
  let parts := before.splitOn "\n"
  let eofNL := e.lo ≥ s.size && s.size > 0 && atC s (s.size-1) == '\n'
  let ln := if eofNL then parts.length-1 else parts.length
  let raw := ls[ln-1]?.getD ""
  let raw := if raw.endsWith "\r" then (raw.dropEnd 1).toString else raw
  let col := if eofNL then raw.length+2 else (parts.getLast?.getD "").length+1
  let endLine := span (fun c => c != '\n' && c != '\r') s e.lo
  let caret := max 1 (sub s e.lo (min e.hi endLine)).toUTF8.size
  let lnum := toString ln
  let bar := spaces lnum.length ++ " |"
  let lines := [bar, lnum ++ " | " ++ raw,
    bar ++ " " ++ spaces (col-1) ++ String.ofList (List.replicate caret '^'), e.msg]
  "Error:   × TOML parse error at line " ++ lnum ++ ", column " ++ toString col ++ "\n" ++
    String.join ((lines.flatMap wrapped).map (fun l => "  │ " ++ l ++ "\n")) ++ "  │ \n\n"

structure Key extends Loc where
  name : String
  deriving Inhabited

inductive Kind where | implicitTab | dotted | header | inlineTab
  deriving Inhabited, BEq

inductive V where
  | str (p : Loc) (data : String)
  | bool (p : Loc) (data : Bool)
  | num (p : Loc) (floating : Bool) (value : String)
  | date (p : Loc)
  | arr (p : Loc) (isTables : Bool) (revItems : List V)
  | tab (p : Loc) (kind : Kind) (fields : List (Key × V))
  deriving Inhabited

def V.loc : V → Loc
  | .str p _ | .bool p _ | .num p _ _ | .date p | .arr p _ _ | .tab p _ _ => p

def V.typeName : V → String
  | .str .. => "string" | .bool .. => "boolean" | .num _ true _ => "float"
  | .num _ false _ => "integer" | .date _ => "datetime" | .arr _ true _ => "array of tables"
  | .arr _ false _ => "array" | .tab .. => "inline table"

def hexChars : Nat → Nat → List Char
  | 0, _ => []
  | fuel+1, n =>
    let d := n % 16
    let c := Char.ofNat (if d < 10 then 48+d else 87+d)
    if n < 16 then [c] else hexChars fuel (n/16) ++ [c]

def strQuoted (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun
    | '\n' => "\\n" | '\t' => "\\t" | '\r' => "\\r" | '\\' => "\\\\" | '"' => "\\\""
    | '\x00' => "\\0"
    | c =>
      let n := c.toNat
      if n < 32 || (0x7f ≤ n && n ≤ 0xa0) || [0x200b,0x200c,0x200d,0x2028,0x2029,0xfeff].contains n then
        "\\u{" ++ String.ofList (hexChars 6 n) ++ "}"
      else String.singleton c) ++ "\""

def V.found : V → String
  | .str _ s => "string " ++ strQuoted s
  | .bool _ b => "boolean `" ++ (if b then "true" else "false") ++ "`"
  | .num _ f s =>
    (if f then "floating point" else "integer") ++ " `" ++ s ++ "`" ++
      (if !f && s.toInt?.getD 0 ≥ (2 : Int)^127 then " as u128" else if !f && (s.toInt?.getD 0 > (18446744073709551615 : Int) ||
        s.toInt?.getD 0 < (-9223372036854775808 : Int)) then " as i128" else "")
  | .arr .. => "sequence" | .tab .. | .date .. => "map"

def V.expected {α : Type} (v : V) (t : String) : Result α :=
  bad v.loc ("invalid type: " ++ v.found ++ ", expected " ++ t)

def entries (kv : List (Key × V)) : List (Key × V) :=
  kv.mergeSort (fun a b => a.1.name ≤ b.1.name)

def lookup (kv : List (Key × V)) (s : String) : Option V :=
  (kv.find? (fun a => a.1.name == s)).map Prod.snd

def update (kv : List (Key × V)) (k : Key) (v : V) : List (Key × V) :=
  (k,v) :: kv.filter (fun a => a.1.name != k.name)

inductive Put where | assign | header | arrayHeader
  deriving Inhabited, BEq

def duplicate {α : Type} (k : Key) : Result α := bad k.toLoc "duplicate key"

-- Arrays of tables are kept in reverse order, so a nested header always edits the newest item.
def insert (op : Put) (v : V) : List Key → List (Key × V) → Result (List (Key × V))
  | [], kv => pure kv
  | k :: ks, kv => do
    let old := lookup kv k.name
    let newVal ← if ks.isEmpty then
        match old, op with
        | none, .arrayHeader => pure (.arr v.loc true [v])
        | none, _ => pure v
        | some (.arr p true vs), .arrayHeader => pure (.arr p true (v :: vs))
        | some (.tab _ .implicitTab fields), .header => pure (.tab v.loc .header fields)
        | _, _ => duplicate k
      else
        match old with
        | none => pure (.tab k.toLoc (if op == .assign then .dotted else .implicitTab) (← insert op v ks []))
        | some (.tab p kind fields) =>
          if kind == .inlineTab then
            bad k.toLoc "cannot extend value of type inline table with a dotted key"
          else if op == .assign && kind != .dotted then duplicate k
          else pure (.tab p kind (← insert op v ks fields))
        | some (.arr p true (.tab p' kind fields :: vs)) =>
          if op == .assign then duplicate k
          else pure (.arr p true (.tab p' kind (← insert op v ks fields) :: vs))
        | some x => bad k.toLoc ("cannot extend value of type " ++ x.typeName ++ " with a dotted key")
    pure (update kv k newVal)

def setIn (ks : List Key) (v : V) : List Key → List (Key × V) → Result (List (Key × V))
  | [], fields => insert .assign v ks fields
  | k :: ctx, fields => do
    match lookup fields k.name with
    | some (.tab p kind kv) =>
      pure (update fields k (.tab p kind (← setIn ks v ctx kv)))
    | some (.arr p true (.tab p' kind kv :: vs)) =>
      pure (update fields k (.arr p true (.tab p' kind (← setIn ks v ctx kv) :: vs)))
    | _ => duplicate k

end Spin.TomlBase

