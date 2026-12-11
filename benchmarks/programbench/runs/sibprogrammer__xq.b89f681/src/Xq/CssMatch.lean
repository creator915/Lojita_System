import Xq.Types
namespace Xq.CssMatch

open Xq.Types

structure Mark where
  node : Node
  prev : List Node
  next : List Node

abbrev Path := List Mark
abbrev TestFn := Path → Bool

def onNode (f : Node → Bool) : TestFn
  | m :: _ => f m.node
  | [] => false

def elem (n : Node) := n.kind == .start

mutual
def walkOne : Node → List Node → List Node → Path → List Path
  | .mk t cs, before, after, up =>
    if t.kind != .start then [] else
      let p := {node := .mk t cs, prev := before, next := after : Mark} :: up
      p :: walkList cs [] p
def walkList : List Node → List Node → Path → List Path
  | [], _, _ => []
  | n :: ns, before, up =>
    walkOne n before ns up ++ walkList ns (n::before) up
end

def allElements (doc : Node) := walkList doc.kids [] []

def children : TestFn → Path → Bool
  | test, m :: up =>
    let rec go : List Node → List Node → Bool
      | [], _ => false
      | n :: ns, before =>
        (elem n && test ({node := n, prev := before, next := ns} :: m :: up)) ||
        go ns (n::before)
    go m.node.kids []
  | _, [] => false

def siblings (previous many : Bool) (test : TestFn) : TestFn
  | [] => false
  | m :: up =>
    let rec go : List Node → List Node → Bool
      | [], _ => false
      | n :: ns, other =>
        if !elem n then go ns (n::other)
        else
          let mark := if previous then {node := n, prev := ns, next := other : Mark}
                      else {node := n, prev := other, next := ns}
          test (mark :: up) || (many && go ns (n::other))
    if previous then go m.prev (m.node::m.next) else go m.next (m.node::m.prev)

inductive Rel where | desc | child | adj | sib
  deriving BEq

def upAny (test : TestFn) : TestFn
  | [] => false
  | m :: up => test (m::up) || upAny test up

def backward (r : Rel) (test : TestFn) (path : Path) :=
  let up := path.drop 1
  match r with
  | .desc => upAny test up
  | .child => !up.isEmpty && test up
  | .adj => siblings true false test path
  | .sib => siblings true true test path

def forward (r : Rel) (test : TestFn) (p : Path) :=
  match r with
  | .desc => match p with
    | [] => false
    | m :: _ => (walkList m.node.kids [] p).any test
  | .child => children test p
  | .adj => siblings false false test p
  | .sib => siblings false true test p

structure Step where
  rel : Rel
  check : TestFn

abbrev Chain := List Step
abbrev Selectors := List Chain

def chainTest : Chain → TestFn
  | [] => fun _ => false
  | s :: ss => ss.foldl (fun f t p => t.check p && backward t.rel f p) s.check

def matchGroup (qs : Selectors) : TestFn :=
  let tests := qs.map chainTest
  fun p => tests.any (· p)

def relative : Chain → TestFn
  | [] => fun _ => true
  | s :: ss => fun p => forward s.rel (fun q => s.check q && relative ss q) p

def hasMatch (immediate : Bool) (qs : Selectors) : TestFn :=
  let qs := if !immediate then qs else qs.map fun
      | [] => []
      | s :: ss => {s with rel := .child} :: ss
  fun p => qs.any (fun chain => relative chain p)

def attr? (n : Node) (k : String) : Option String :=
  (n.attrs.find? (fun (a,_) => a == k)).map Prod.snd

def htmlSpace (c : Char) :=
  c == ' ' || c == '\n' || c == '\r' || c == '\t' || c == '\x0c'

def wordIn (word s : String) :=
  !word.isEmpty && (s.splitToList htmlSpace).contains word

def attrTest (key op value : String) (ci : Bool) : TestFn := onNode fun n =>
  match attr? n key with
  | none => op == "!="
  | some v =>
    let a := if ci then v.toLower else v
    let b := if ci then value.toLower else value
    if op == "" then true
    else if op == "=" then a == b
    else if op == "!=" then a != b
    else if op == "~=" then wordIn b a
    else if op == "|=" then a == b || a.startsWith (b ++ "-")
    else if op == "^=" then !b.isEmpty && a.startsWith b
    else if op == "$=" then !b.isEmpty && a.endsWith b
    else if op == "*=" then !b.isEmpty && a.contains b
    else false

def indexAt (last ofType : Bool) : Path → Nat
  | [] => 0
  | m :: _ =>
    1 + ((if last then m.next else m.prev).countP
      (fun n => elem n && (!ofType || n.name == m.node.name)))

def signed (s : String) : Option Int :=
  if s.startsWith "+" then ((s.drop 1).toString.toNat?).map Int.ofNat else s.toInt?

def nthFormula (arg : String) : Option (Int × Int) := do
  let v := arg.trimAscii.toString.toLower
  if v == "odd" then return (2,1)
  if v == "even" then return (2,0)
  match v.splitOn "n" with
  | [b] => return (0, ← signed b)
  | [a,b] =>
    let x ← if a == "" || a == "+" then some 1 else if a == "-" then some (-1) else signed a
    let tail := b.trimAsciiStart.toString
    if tail.isEmpty then return (x,0)
    if !tail.startsWith "+" && !tail.startsWith "-" then none else
      let k ← (tail.drop 1).trimAsciiStart.toString.toNat?
      return (x, if tail.startsWith "-" then -Int.ofNat k else Int.ofNat k)
  | _ => none

def nth (last ofType : Bool) (a b : Int) (p : Path) :=
  let i : Int := Int.ofNat (indexAt last ofType p)
  if a == 0 then i == b else (i-b) % a == 0 && (i-b)/a >= 0

def ownText (n : Node) :=
  String.join (n.kids.filterMap fun c => if c.kind == .txt || c.kind == .cdata then some c.value else none)

def langIs (want : String) : TestFn
  | [] => false
  | m :: up =>
    match (attr? m.node "lang").orElse (fun _ => attr? m.node "xml:lang") with
    | none => langIs want up
    | some v => let s := v.toLower; s == want || s.startsWith (want ++ "-")

def enabledType (n : Node) :=
  ["button","input","option","optgroup","select","textarea","fieldset"].contains n.name

def fieldDisabled : TestFn
  | c :: m :: up =>
    let exempt := c.node.name == "legend" && !(c.prev.any fun n => elem n && n.name == "legend")
    (m.node.name == "fieldset" && (attr? m.node "disabled").isSome && !exempt) || fieldDisabled (m :: up)
  | _ => false

def disabled (p : Path) :=
  match p with
  | [] => false
  | m :: up => enabledType m.node &&
    ((attr? m.node "disabled").isSome || fieldDisabled p ||
      (m.node.name == "option" && up.head?.any fun (parent : Mark) =>
        parent.node.name == "optgroup" && (attr? parent.node "disabled").isSome))

def checked (n : Node) :=
  (n.name == "option" && (attr? n "selected").isSome) ||
  (n.name == "input" && ["checkbox","radio"].contains ((attr? n "type").getD "").toLower &&
    (attr? n "checked").isSome)

def noKids (n : Node) :=
  !(n.kids.any fun c => elem c || ((c.kind == .txt || c.kind == .cdata) && !c.value.isEmpty))

def simplePseudo (name : String) : Option TestFn :=
  match name with
  | "root" | "scope" => some (fun p => p.length == 1)
  | "empty" => some (onNode noKids)
  | "first-child" => some (nth false false 0 1)
  | "last-child" => some (nth true false 0 1)
  | "only-child" => some (fun p => indexAt false false p == 1 && indexAt true false p == 1)
  | "first-of-type" => some (nth false true 0 1)
  | "last-of-type" => some (nth true true 0 1)
  | "only-of-type" => some (fun p => indexAt false true p == 1 && indexAt true true p == 1)
  | "link" | "any-link" => some (onNode fun n => ["a","area","link"].contains n.name && (attr? n "href").isSome)
  | "enabled" => some (fun p => onNode enabledType p && !disabled p)
  | "disabled" => some disabled
  | "checked" => some (onNode checked)
  | "input" => some (onNode fun n => ["input","select","textarea","button"].contains n.name)
  | "active" | "focus" | "hover" | "visited" | "target" => some (fun _ => false)
  | _ => none

end Xq.CssMatch
