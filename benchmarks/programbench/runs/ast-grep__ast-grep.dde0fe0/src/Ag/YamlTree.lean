import Std
import Ag.Types
import Ag.Syntax
import Ag.DataTree
namespace Ag.YamlTree
open Ag.Types Ag.Syntax

structure Line where
  val : List Char
  pos : Pos
  deriving Inhabited

def dropWS (p : Pos) (cs : List Char) : Line :=
  let (pad,v) := cs.span Char.isWhitespace
  ⟨v,move p pad⟩

private def rtrim (cs : List Char) := (cs.reverse.dropWhile Char.isWhitespace).reverse

def lines (s : String) : List Line :=
  let (_,acc) := (s.splitOn "\n").foldl (fun (st : Pos × List Line) l =>
    let cs := l.toList
    let z := dropWS st.1 (rtrim cs)
    let e := bump (move st.1 cs) '\n'
    (e,if z.val.isEmpty then st.2 else z::st.2)) ({},[])
  acc.reverse

private def beforeColon (xs : List Char) (quote : Option Char := none) : List Char × List Char :=
  match xs with
  | [] => ([],[])
  | c::cs =>
    if quote.isNone && c == ':' && (cs.isEmpty || (cs.headD ' ').isWhitespace) then ([],xs)
    else
      let next := if quote == some c then none else if quote.isNone && (c == '"' || c == '\'') then some c else quote
      let (l,r) := beforeColon cs next
      (c::l,r)

private def beforeComment (xs : List Char) (space : Bool := true) (q : Option Char := none) : List Char × List Char :=
  match xs with
  | [] => ([],[])
  | c::cs =>
    if q.isNone && space && c == '#' then ([],xs)
    else let (a,b) := beforeComment cs c.isWhitespace (if q == some c then none else if q.isNone && (c == '"' || c == '\'') then some c else q)
         (c::a,b)

private def scalarK (s : String) :=
  if ["true","false"].contains s.toLower then "boolean_scalar"
  else if ["null","~"].contains s.toLower then "null_scalar"
  else if s.toInt?.isSome then "integer_scalar"
  else if s.contains '.' && ((s.replace "." "").toInt?).isSome then "float_scalar" else "string_scalar"

def flow (fuel : Nat) (cs₀ : List Char) (p₀ : Pos) : N :=
  let ⟨cs,p⟩ := dropWS p₀ (rtrim cs₀)
  let v := String.ofList cs
  let makePlain := fun _ : Unit => node "plain_scalar" [atom (scalarK v) cs true p]
  let n := match fuel with
    | 0 => makePlain ()
    | k+1 => Id.run do
      let h := cs.headD ' '
      if h == '"' || h == '\'' then
        let b := atom (String.singleton h) [h] false p
        let hasClose := cs.getLast? == some h && cs.length > 1
        let mid := if hasClose then (cs.drop 1).dropLast else cs.drop 1
        let pos := move b.b mid
        return .mk {k := if h == '"' then "double_quote_scalar" else "single_quote_scalar", a := p, b := move p cs}
          ([b] ++ (if hasClose then [atom (String.singleton h) [h] false pos] else []))
      if h == '[' || h == '{' then
        let op := atom (String.singleton h) [h] false p
        let mut parts : List N := []
        let mut pos := op.b
        let interior := String.ofList (cs.drop 1).dropLast
        for value in (interior.splitOn ",").zipIdx do
          let val := value.1.toList
          let prepend := if value.2 > 0 then [atom "," [','] false pos] else []
          pos := if value.2 > 0 then bump pos ',' else pos
          let (lhs,rhs) := beforeColon val
          let cell := if h == '{' && !rhs.isEmpty then
            let a := move pos lhs
            node "flow_pair" [flow k lhs pos,atom ":" [':'] false a,flow k (rhs.drop 1) (bump a ':')]
            else flow k val pos
          parts := parts ++ prepend ++ (if (rtrim val).isEmpty then [] else [cell])
          pos := move pos val
        let close := cs.getLastD ']'
        return node (if h == '[' then "flow_sequence" else "flow_mapping") ([op] ++ parts ++ [atom (String.singleton close) [close] false pos])
      return makePlain ()
  node "flow_node" [n]

def isDash (l : Line) := l.val.head? == some '-' && (l.val[1]?.all Char.isWhitespace)

mutual
private def item (fuel : Nat) (l : Line) (tail : List Line) (endPos : Option Pos) : List N :=
  match fuel with
  | 0 => [flow l.val.length l.val l.pos]
  | n+1 => Id.run do
    let (code,cm) := beforeComment l.val
    let comments := if cm.isEmpty then [] else [atom "comment" cm true (move l.pos code)]
    if (rtrim code).isEmpty then return comments
    if isDash l then
      let op := atom "-" ['-'] false l.pos
      let entry := dropWS op.b (code.drop 1)
      let rows := if entry.val.isEmpty then tail else entry::tail
      return [node "block_sequence_item" ([op] ++ block n rows endPos)] ++ comments
    let (key,other) := beforeColon (rtrim code)
    if other.isEmpty || l.val.head? == some '{' then return [flow (code.length+1) code l.pos] ++ comments
    let pa := move l.pos key
    let op := atom ":" [':'] false pa
    let val := dropWS op.b (other.drop 1)
    let values := if !val.val.isEmpty then [flow (val.val.length+1) val.val val.pos] else block n tail endPos
    return [node "block_mapping_pair" ([flow (key.length+1) key l.pos, op] ++ values)] ++ comments

private def siblings (fuel : Nat) (ls : List Line) (endPos : Option Pos) : List N :=
  match fuel,ls with
  | n+1, l::rest =>
    let (nested,rem) := rest.span (fun q => q.pos.col > l.pos.col || (!isDash l && isDash q && q.pos.col == l.pos.col))
    item n l nested (if rem.isEmpty then endPos else none) ++ siblings n rem endPos
  | _,_ => []

private def block (fuel : Nat) (ls : List Line) (endPos : Option Pos) : List N :=
  match fuel,ls with
  | n+1, l::_ =>
    let children := siblings n ls endPos
    if children.isEmpty then [] else
    let ns := children.filter (fun t => t.k != "comment")
    let isSeq := isDash l
    if !isSeq && !ns.any (·.k == "block_mapping_pair") then children else
    let t := node (if isSeq then "block_sequence" else "block_mapping") children
    [node "block_node" [N.mk {t.d with b := endPos.getD t.b} t.cs]]
  | _,_ => []
end

def tree (s : String) : N :=
  let ls := lines s
  let ep := move {} s.toList
  let start := ls.head?.filter (fun l => l.val == "---".toList)
  let op := start.toList.map (fun l => atom "---" l.val false l.pos)
  let body := block (ls.length * 10 + 8) (ls.drop op.length) (some ep)
  let ns := op ++ body
  Ag.DataTree.document "stream" s (if ns.isEmpty then [] else [node "document" ns])

end Ag.YamlTree
