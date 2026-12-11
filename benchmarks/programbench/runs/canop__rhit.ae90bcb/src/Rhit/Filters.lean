import Rhit.Types
import Rhit.Regex
import Rhit.Temporal
namespace Rhit.Filters

open Rhit.Types

private abbrev Filter := Hit → Bool

private def trimmed (s : String) : String := s.trimAscii.toString

private def leadingNot (s : String) : Bool × String :=
  match s.toList with
  | '!'::rest => (true, String.ofList rest)
  | _ => (false, s)

private def intError (kind : String) :=
  "ParseIntError { kind: " ++ kind ++ " }"

private def unsigned (limit : Nat) (cs : List Char) : Except String Nat := do
  if cs.isEmpty then throw (intError "Empty")
  let ds := match cs with
    | '+'::d::more => d::more
    | ds => ds
  ds.foldlM (fun n d => do
    if !d.isDigit then throw (intError "InvalidDigit")
    let next := n*10 + (d.toNat - 48)
    if next > limit then throw (intError "PosOverflow")
    pure next) 0

private def statusNumber (s : String) : Except String Nat :=
  (unsigned 65535 s.toList).mapError (fun msg => "Error: StatusFilter(ParseInt(" ++ msg ++ "))\n")

private structure CodeRange where
  exclude : Bool
  lo : Nat
  hi : Nat

private def statusRule (s : String) : Except String CodeRange := do
  let (neg, rest) := leadingNot (trimmed s)
  let body := trimmed rest
  match body.toList with
  | [n,'x','x'] =>
    if n ≥ '2' && n ≤ '5' then
      let lo := (n.toNat - 48) * 100
      return ⟨neg, lo, lo+99⟩
  | _ => pure ()
  match body.splitOn "-" with
  | a::b::_ => pure ⟨neg, ← statusNumber a, ← statusNumber b⟩
  | _ =>
    let n ← statusNumber body
    return ⟨neg, n, n⟩

private def statuses (s : String) : Except String Filter := do
  let rules ← (s.splitOn ",").mapM statusRule
  let pos := rules.filter (fun r => !r.exclude)
  let neg := rules.filter CodeRange.exclude
  return fun h =>
    let code := h.status.toNat?.getD 65536
    let inside := fun (r : CodeRange) => code ≥ r.lo && code ≤ r.hi
    (pos.isEmpty || pos.any inside) && !neg.any inside

private def method (s : String) : Filter :=
  let (neg, raw) := leadingNot s
  let s := trimmed raw
  let value := if s.isEmpty || s == "none" then "none" else
    if ["GET","HEAD","POST","PUT","PATCH","DELETE","OPTIONS","CONNECT","TRACE"].contains s then s else "other"
  fun h => (h.method == value) != neg

private def onText (field : Hit → String) (p : Except String (String → Bool)) :
    Except String Filter :=
  p.map fun f h => f (field h)

private def addFilter (soFar : Filter) (value : Option String) (make : String → Except String Filter) :
    Except String Filter :=
  match value with
  | none => .ok soFar
  | some s => (make s).map fun f h => soFar h && f h

/-- Compile once, in CLI error-reporting order. Date shortcuts use the span
    of the discovered input, not the subset left by any other predicate. -/
def build (c : Config) (hits : List Hit) : Except String (Hit → Bool) := do
  let f ← addFilter (fun _ => true) c.dateFilter (Rhit.Temporal.date · hits)
  let f ← addFilter f c.ipFilter (fun s => onText Hit.ip (Regex.compileFilter s))
  let f ← addFilter f c.methodFilter (fun s => .ok (method s))
  let f ← addFilter f c.pathFilter (fun s => onText Hit.path (Regex.compileFilter s))
  let f ← addFilter f c.refFilter (fun s => onText Hit.referer (Regex.compileFilter s))
  let f ← addFilter f c.statusFilter statuses
  addFilter f c.timeFilter Rhit.Temporal.time

end Rhit.Filters
