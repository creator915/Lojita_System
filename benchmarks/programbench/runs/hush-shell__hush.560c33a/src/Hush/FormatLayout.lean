import Hush.Types
import Hush.FormatCommand
namespace Hush.FormatLayout

open Hush.Types

-- A fold over the shared rose tree; the algebras for layout and name resolution
-- both get child results in source order, without a recursion-depth cutoff.
mutual
  def fold (alg : Node → List α → α) : Node → α
    | n@(.mk _ _ _ ns) => alg n (foldList alg ns)
  def foldList (alg : Node → List α → α) : List Node → List α
    | [] => []
    | n :: ns => fold alg n :: foldList alg ns
end

structure Layout where
  depth : Nat := 0
  flat : Bool := false

abbrev Doc := Layout → String

private def Layout.pad (c : Layout) : String :=
  if c.flat then "" else String.ofList (List.replicate c.depth '\t')

private def Layout.sep (c : Layout) : String := if c.flat then " " else "\n"
private def Layout.down (c : Layout) : Layout := { c with depth := c.depth+1 }
private def compact : Layout := ⟨0, true⟩

private def nth (ds : List Doc) (i : Nat) : Doc := ds[i]?.getD (fun _ => "")

private def joined (c : Layout) (ds : List Doc) (delim : String) : String :=
  String.intercalate delim (ds.map fun d => c.pad ++ d c)

private def commas (ds : List Doc) : String :=
  String.intercalate ", " (ds.map (fun d => d compact))

private def container (left right : String) (ds : List Doc) (c : Layout) : String :=
  if ds.isEmpty then left ++ right else
    left ++ c.sep ++ joined c.down ds ("," ++ c.sep) ++ c.sep ++ c.pad ++ right

private def bodyLines (c : Layout) (d : Doc) : String :=
  let body := d c.down
  if body.isEmpty then "" else c.sep ++ body

private def endLine (c : Layout) : String := c.sep ++ c.pad ++ "end"

private def algebra (n : Node) (ds : List Doc) : Doc := fun c =>
  let a := nth ds 0
  let b := nth ds 1
  match n.tag with
  | "block" => joined c ds (if c.flat then "; " else c.sep)
  | "program" => a c ++ c.sep ++ b c
  | "str" => (dq n.val).replace "'" "\\'"
  | "byte" => "'" ++ (slashQuote n.val '\'').replace "\"" "\\\"" ++ "'"
  | "bin" => "(" ++ a compact ++ " " ++ n.val ++ " " ++ b compact ++ ")"
  | "un" => "(" ++ n.val ++ " " ++ a compact ++ ")"
  | "try" => "(" ++ a compact ++ " ?)"
  | "call" => a compact ++ "(" ++ commas ds.tail ++ ")"
  | "dot" => a compact ++ "." ++ n.val
  | "index" => a compact ++ "[" ++ b compact ++ "]"
  | "array" => container "[" "]" ds c
  | "dict" => container "@[" "]" ds c
  | "pair" => n.val ++ ": " ++ a c
  | "params" => commas ds
  | "function" => if c.flat then "function(" ++ a compact ++ ") " ++ (if b compact == "" then "" else b compact ++ " ") ++ "end"
    else "function(" ++ a compact ++ ")" ++ c.sep ++ b c.down ++ endLine c
  | "resolvedFn" =>
    if c.flat then "function(" ++ n.val ++ ") " ++ (if a c == "" then "" else a c ++ " ") ++ " " ++ (if b c == "" then "" else b c ++ " ") ++ "end"
    else "function(" ++ n.val ++ ")" ++ c.sep ++ a c.down ++ c.sep ++ b c.down ++ endLine c
  | "let" => "let " ++ n.val ++ " = " ++ a c
  | "assign" => a compact ++ " = " ++ b c
  | "break" => "break"
  | "return" => if ds.isEmpty then "return nil" else "return " ++ a c
  | "while" => "while " ++ a compact ++ " do" ++ bodyLines c b ++ endLine c
  | "for" => "for " ++ n.val ++ " in " ++ a compact ++ " do" ++ bodyLines c b ++ endLine c
  | "if" =>
    let alt := match ds[2]? with
      | some d => c.sep ++ c.pad ++ "else" ++ bodyLines c d
      | none => ""
    "if " ++ a compact ++ " then" ++ bodyLines c b ++ alt ++ endLine c
  | "cmd" | "resolvedCmd" =>
    let ss := FormatCommand.lines (n.tag == "resolvedCmd") n.kids
    let body := String.intercalate (";" ++ c.sep) (ss.map (c.down.pad ++ ·))
    n.val ++ (if ss.isEmpty then "" else c.sep ++ body) ++ c.sep ++ c.pad ++ "}"
  | "bad" => "***ill-formed***"
  | _ => n.val

def render (tree : Node) : String := fold algebra tree {}

end Hush.FormatLayout

