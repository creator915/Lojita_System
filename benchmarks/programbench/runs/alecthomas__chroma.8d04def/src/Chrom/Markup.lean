import Chrom.Types
namespace Chrom.Markup

abbrev Attrs := List (String × String)

structure Event where
  ty : String
  name : String := ""
  attr : Attrs := []
  line : Nat := 1
  deriving Inhabited, Repr

def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat-48)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat-87) else none

def hexNat (cs : List Char) : Option Nat := cs.foldlM (fun x c => (hexVal c).map (fun n => x*16+n)) 0

def entity (s : String) : Option String :=
  match s with
  | "quot" => some "\"" | "apos" => some "'" | "lt" => some "<" | "gt" => some ">" | "amp" => some "&"
  | _ =>
    let n := if s.startsWith "#x" then hexNat (s.toList.drop 2) else if s.startsWith "#" then (s.drop 1).toString.toNat? else none
    n.map (fun d => String.singleton (Char.ofNat d))

def unescape (s : String) := match s.splitOn "&" with
  | [] => ""
  | a::as => as.foldl (fun (acc piece : String) =>
    match piece.splitOn ";" with
    | k::b::bs => acc ++ ((entity k).getD ("&" ++ k ++ ";")) ++ String.intercalate ";" (b::bs)
    | _ => acc ++ "&" ++ piece) a

def checkEntities (src : String) : Option String := (src.splitOn "&").drop 1 |>.findSome? fun chunk =>
  let name := String.ofList (chunk.toList.takeWhile fun c => c.isAlphanum || c == '#')
  let closed := (chunk.drop name.length).startsWith ";"
  if closed && (entity name).isSome then none else
    some ("invalid character entity &" ++ name ++ (if closed then ";" else " (no semicolon)"))

def untilSeq (endChars : List Char) (input : List Char) : List Char × List Char := loop input [] where
  loop : List Char → List Char → List Char × List Char
    | [], acc => (acc.reverse,[])
    | c::cs, acc => if endChars.isPrefixOf (c::cs) then (acc.reverse,c::cs) else loop cs (c::acc)

def incrLine (l : Nat) (s : List Char) := l+s.count '\n'

def problem (l : Nat) (s : String) := "XML syntax error on line " ++ toString l ++ ": " ++ s
def nameChar (c : Char) := c.isAlphanum || c == '_' || c == '-' || c == ':' || c == '.' || c.toNat ≥ 128

def attrsAux (n : Nat) (input : List Char) (line : Nat) (a : Attrs) : Except String (Attrs × Bool × List Char × Nat) := do
  let l := incrLine line (input.takeWhile Char.isWhitespace)
  let tail := input.dropWhile Char.isWhitespace
  match n,tail with
  | _, '>' :: cs => return (a.reverse,false,cs,l)
  | _, '/' :: '>' :: cs => return (a.reverse,true,cs,l)
  | n+1, c::cs =>
    if !nameChar c then throw (problem l "expected attribute name in element")
    let k := (c :: cs.takeWhile nameChar)
    let after := (cs.dropWhile nameChar)
    let l := incrLine l (after.takeWhile Char.isWhitespace)
    let '='::vs := after.dropWhile Char.isWhitespace | throw (problem l "attribute name without = in element")
    let l := incrLine l (vs.takeWhile Char.isWhitespace)
    let q :: ds := vs.dropWhile Char.isWhitespace | throw (problem l "unexpected EOF")
    unless q == '\'' || q == '"' do throw (problem l "unquoted or missing attribute value in element")
    let value := ds.takeWhile (· != q)
    let l := incrLine l value
    if value.contains '<' then throw (problem l "unescaped < inside quoted string")
    if let some err := checkEntities (String.ofList value) then throw (problem l err)
    let _ :: rest := ds.dropWhile (· != q) | throw (problem l "unexpected EOF")
    return ← attrsAux n rest l ((String.ofList k,unescape (String.ofList value))::a)
  | _, [] => throw (problem l "unexpected EOF")
  | 0, _ => throw (problem l "invalid attributes")

def tokenize (s : String) : List Event := loop (s.length+1) s.toList [] 1 [] where
  loop : Nat → List Char → List String → Nat → List Event → List Event
    | _, [], stack, l, acc =>
      if stack.isEmpty then acc.reverse else ({ty:="bad",name:=problem l "unexpected EOF"}::acc).reverse
    | 0, _, _, l, acc => ({ty:="bad",name:=problem l "unexpected EOF"}::acc).reverse
    | n+1, cs@(c::rest), stack, l, acc =>
      if c != '<' then
        let chunk := cs.takeWhile (· != '<')
        loop n (cs.dropWhile (· != '<')) stack (incrLine l chunk)
          ({ty:="text",name:=unescape (String.ofList chunk),line:=l}::acc)
      else if "?".toList.isPrefixOf rest || "!--".toList.isPrefixOf rest || "!".toList.isPrefixOf rest then
        let (startMark,endMark) :=
          if "?".toList.isPrefixOf rest then ("?","?>") else if "!--".toList.isPrefixOf rest then ("!--","-->")
          else if "![CDATA[".toList.isPrefixOf rest then ("![CDATA[","]]>") else ("!",">")
        let (v,tail) := untilSeq endMark.toList (rest.drop startMark.length)
        let l' := incrLine l v
        if tail.isEmpty then ({ty:="bad",name:=problem l' "unexpected EOF"}::acc).reverse
        else
          let es := if startMark == "![CDATA[" then {ty:="text",name:=String.ofList v,line:=l}::acc else acc
          loop n (tail.drop endMark.length) stack l' es
      else if rest.head? == some '/' then
        let tag := String.ofList ((rest.drop 1).takeWhile nameChar)
        let ds := ((rest.drop 1).dropWhile nameChar).dropWhile Char.isWhitespace
        if tag.isEmpty && ds.isEmpty then ({ty:="bad",name:=problem l "unexpected EOF"}::acc).reverse
        else if ds.head? != some '>' then ({ty:="bad",name:=problem l "invalid characters between </ and >"}::acc).reverse
        else if stack.head? != some tag then
          let msg := match stack with
            | [] => "unexpected end element </" ++ tag ++ ">"
            | x::_ => "element <" ++ x ++ "> closed by </" ++ tag ++ ">"
          ({ty:="bad",name:=problem l msg}::acc).reverse
        else loop n (ds.drop 1) (stack.drop 1) l ({ty:="end",name:=tag,line:=l}::acc)
      else
        let tag := String.ofList (rest.takeWhile nameChar)
        if tag.isEmpty then ({ty:="bad",name:=problem l (if rest.isEmpty then "unexpected EOF" else "expected element name after <")}::acc).reverse
        else match attrsAux n (rest.dropWhile nameChar) l [] with
          | .error err => ({ty:="bad",name:=err}::acc).reverse
          | .ok (a,close,ds,l') =>
            let es := {ty:="start",name:=tag,attr:=a,line:=l}::acc
            loop n ds (if close then stack else tag::stack) l' (if close then {ty:="end",name:=tag,line:=l'}::es else es)

end Chrom.Markup
