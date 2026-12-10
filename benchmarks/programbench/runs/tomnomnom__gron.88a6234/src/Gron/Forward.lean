import Gron.Types
import Gron.Ident
namespace Gron.Forward

open Gron.Types Gron.Ident

private def reserved : String → Bool
  | "break" | "case" | "catch" | "class" | "const" | "continue" | "debugger"
  | "default" | "delete" | "do" | "else" | "export" | "extends"
  | "false" | "finally" | "for" | "function" | "if" | "import" | "in"
  | "instanceof" | "new" | "null" | "return" | "super" | "switch" | "this"
  | "throw" | "true" | "try" | "typeof" | "var" | "void" | "while" | "with"
  | "yield" => true
  | _ => false

private def isIdentifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => identStart c && cs.all identRest && !reserved s

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then '0'.toNat + n else 'A'.toNat + (n - 10))

private def escapeChar (out : String) (c : Char) : String :=
  let n := c.toNat
  match n with
  | 0x08 => out ++ "\\b"
  | 0x09 => out ++ "\\t"
  | 0x0A => out ++ "\\n"
  | 0x0C => out ++ "\\f"
  | 0x0D => out ++ "\\r"
  | 0x22 => out ++ "\\\""
  | 0x5C => out ++ "\\\\"
  | _ =>
    if n < 0x20 || (0x7F ≤ n && n ≤ 0x9F) || n == 0x2028 || n == 0x2029 then
      let out := (out ++ "\\u").push (hexDigit (n / 4096 % 16))
      let out := out.push (hexDigit (n / 256 % 16))
      let out := out.push (hexDigit (n / 16 % 16))
      out.push (hexDigit (n % 16))
    else out.push c

private def quoted (s : String) : String := (s.foldl escapeChar "\"").push '"'

-- An object's sort key is its assignment-syntax field token, even when
-- displaying the path as JSON. Do not natural-sort digits inside names.
private inductive FieldToken where
  | ident (name : String)
  | bracket (literal : String)

private def fieldToken (s : String) : FieldToken :=
  if isIdentifier s then .ident s else .bracket (quoted s)

private def fieldLE : FieldToken → FieldToken → Bool
  | .ident a, .ident b | .bracket a, .bracket b => decide (a ≤ b)
  | .ident _, .bracket _ => true
  | .bracket _, .ident _ => false

private inductive Ink where
  | ident | stringLit | numberLit | keyword | punct

private def tint (o : Opts) (ink : Ink) (s : String) : String :=
  if !o.color then s else
    let pre := match ink with
      | .ident     => "\x1b[34;1m"
      | .stringLit => "\x1b[33m"
      | .numberLit => "\x1b[31m"
      | .keyword   => "\x1b[36m"
      | .punct     => "\x1b[35m"
    let post := match ink with
      | .ident => "\x1b[0;22m"
      | _ => "\x1b[0m"
    pre ++ s ++ post

-- In JSON mode the path buffer holds comma-separated components without
-- the enclosing brackets. Even an empty field name has a nonempty token.
private def component (path t : String) : String :=
  if path.isEmpty then t else path ++ "," ++ t

private def subscript (o : Opts) (path t : String) : String :=
  if o.json then component path t
  else path ++ tint o .punct "[" ++ t ++ tint o .punct "]"

private def withField (o : Opts) (path : String) : FieldToken → String
  | .ident name =>
    if o.json then component path (tint o .stringLit ("\"" ++ name ++ "\""))
    else path ++ "." ++ tint o .ident name
  | .bracket lit => subscript o path (tint o .stringLit lit)

private def withIndex (o : Opts) (path : String) (i : Nat) : String :=
  subscript o path (tint o .numberLit (toString i))

private def value (o : Opts) : J → String
  | .null => tint o .keyword "null"
  | .bool b => tint o .keyword (if b then "true" else "false")
  | .num s => tint o .numberLit s
  | .str s => tint o .stringLit (quoted s)
  | .arr _ => tint o .punct "[]"
  | .obj _ => tint o .punct "{}"

private def statement (o : Opts) (out path : String) (j : J) : String :=
  if o.json then
    let op := tint o .punct "["
    let cl := tint o .punct "]"
    out ++ op ++ op ++ path ++ cl ++ "," ++ value o j ++ cl ++ "\n"
  else out ++ path ++ " = " ++ value o j ++ ";\n"

private theorem elem_lt {items : List J} (x : {v // v ∈ items}) :
    sizeOf x.val < sizeOf (J.arr items) := by
  have h := List.sizeOf_lt_of_mem x.property
  simp only [J.arr.sizeOf_spec]
  omega

private theorem field_lt {fields : List (String × J)} (x : {f // f ∈ fields}) :
    sizeOf x.val.2 < sizeOf (J.obj fields) := by
  obtain ⟨⟨k, v⟩, hk⟩ := x
  have h := List.sizeOf_lt_of_mem hk
  simp only [Prod.mk.sizeOf_spec] at h
  simp only [J.obj.sizeOf_spec]
  omega

-- A node precedes its descendants. At the first unequal path component
-- children are ordered by fieldLE (objects) or by numeric index (arrays).
-- Only siblings need sorting; no list of full paths or global sort is needed.
private def emit (o : Opts) (path : String) (j : J) (out : String) : String :=
  let out := statement o out path j
  match j with
  | .arr items =>
    (items.attach.foldl (fun (st : Nat × String) x =>
      (st.1 + 1, emit o (withIndex o path st.1) x.val st.2)) (0, out)).2
  | .obj fields =>
    let ts := fields.attach.map (fun x => (fieldToken x.val.1, x))
    let ordered := if o.noSort then ts else ts.mergeSort (fun a b => fieldLE a.1 b.1)
    ordered.foldl (fun buf t => emit o (withField o path t.1) t.2.val.2 buf) out
  | _ => out
termination_by sizeOf j
decreasing_by all_goals first | apply elem_lt | apply field_lt

def render (o : Opts) (p : Path) (j : J) : String :=
  let root := if o.json then "" else tint o .ident "json"
  let path := p.foldl (fun acc k => match k with
    | .field s => withField o acc (fieldToken s)
    | .index i => withIndex o acc i) root
  emit o path j ""

end Gron.Forward
