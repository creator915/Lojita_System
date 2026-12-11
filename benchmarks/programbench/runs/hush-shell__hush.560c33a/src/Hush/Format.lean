import Hush.Types
import Hush.FormatCommand
import Hush.FormatLayout
namespace Hush.Format

open Hush.Types

def ast (tree : Node) : String := FormatLayout.render tree

private def slot (i : Nat) : String := "#" ++ toString i

private abbrev Scope := List (String × Nat)

-- Block scopes delimit names; only a function boundary starts a new slot space.
private structure Frame where
  scopes : List Scope := [[]]
  next : Nat := 0
  declRev : List String := []
  captures : List (Nat × Nat) := []
  selfSlot : Option Nat := none
  loops : Nat := 0
  deriving Inhabited

private structure Env where
  cur : Frame
  parents : List Frame := []
  diagRev : List Diag := []

private abbrev Check := StateM Env
private abbrev Code := Check Node

private def alloc (kind : String) (f : Frame) : Nat × Frame :=
  (f.next, { f with next := f.next + 1,
                    declRev := ("let " ++ slot f.next ++ ": " ++ kind) :: f.declRev })

private def rootFrame : Frame :=
  let (i, f) := alloc "auto" {}
  { f with scopes := [[("std", i)]] }

private def declarations (f : Frame) (p : Pos) : Node :=
  .mk "block" "" p (f.declRev.reverse.map fun line => leaf "slotLine" line p)

private def err (p : Pos) (msg : String) : Check Unit :=
  modify fun e => { e with diagRev := ⟨p, msg⟩ :: e.diagRev }

private def bindName (name : String) (p : Pos) : Check Nat := do
  let e ← get
  let s := e.cur.scopes.headD []
  match s.lookup name with
  | some i =>
    err p ("duplicate variable '" ++ name ++ "'")
    return i
  | none =>
    let (i, f) := alloc "auto" e.cur
    set { e with cur := { f with scopes := ((name, i) :: s) :: f.scopes.tail } }
    return i

private def captureSlot (i : Nat) (f : Frame) : Nat × Frame :=
  match f.captures.lookup i with
  | some j => (j, f)
  | none =>
    let (j, f') := alloc ("capture " ++ slot i) f
    (j, { f' with captures := (i, j) :: f'.captures })

-- Search outwards, installing one capture per crossed function on the way back.
private def findSlot (name : String) (f : Frame) (parents : List Frame) :
    Option (Nat × Frame × List Frame) :=
  match f.scopes.findSome? (fun s => s.lookup name) with
  | some i => some (i, f, parents)
  | none =>
    match parents with
    | [] => none
    | g :: rest => do
      let (i, g', rest') ← findSlot name g rest
      let (j, f') := captureSlot i f
      return (j, f', g' :: rest')

private def useName (name : String) (p : Pos) : Check String := do
  let e ← get
  match findSlot name e.cur e.parents with
  | some (i, f, ps) =>
    set { e with cur := f, parents := ps }
    return slot i
  | none =>
    err p ("undeclared variable '" ++ name ++ "'")
    return name

private def useSelf (p : Pos) : Check String := do
  let e ← get
  if e.parents.isEmpty then
    err p "self keyword outside function"
    return "self"
  match e.cur.selfSlot with
  | some i => return slot i
  | none =>
    let (i, f) := alloc "auto self" e.cur
    set { e with cur := { f with selfSlot := some i } }
    return slot i

private def inScope (loopBody : Bool) (act : Check α) : Check α := do
  let e ← get
  let depth := e.cur.loops + (if loopBody then 1 else 0)
  set { e with cur := { e.cur with scopes := [] :: e.cur.scopes, loops := depth } }
  let x ← act
  modify fun z => { z with cur := { z.cur with scopes := e.cur.scopes, loops := e.cur.loops } }
  return x

private def lowerFn (n : Node) (body : Code) : Code := do
  let e ← get
  set { e with cur := {}, parents := e.cur :: e.parents }
  let params := (n.atN 0).kids
  for param in params do
    let _ ← bindName param.val param.pos
  let b ← body
  let z ← get
  set { z with cur := z.parents.headD e.cur, parents := z.parents.tail }
  return .mk "resolvedFn" (toString params.length) n.pos [declarations z.cur n.pos, b]

private def lowerWord (w : Node) : Code := do
  if w.tag != "word" then return w
  let parts ← w.kids.mapM fun p => do
    if p.tag != "var" then return p
    let k := FormatCommand.varName p.val
    let v ← if k == "self" then useSelf p.pos else useName k p.pos
    return leaf "var" v p.pos
  return .mk "word" w.val w.pos parts

private def segments (sep : String) (ns : List Node) : List (List Node × Option Node) := Id.run do
  let mut groups := []
  let mut rev := []
  for n in ns do
    if n.tag == "sym" && n.val == sep then
      groups := (rev.reverse, some n) :: groups
      rev := []
    else rev := n :: rev
  return ((rev.reverse,none)::groups).reverse

private def commandCode (n : Node) : Code := do
  let mut res := []
  for (pipe,semi) in segments ";" n.kids do
    let chain := segments "|" pipe
    for (stage,bar) in chain do
      let core := stage.dropWhile FormatCommand.envWord
      let builtin := (core.head?).any FormatCommand.builtName
      if builtin && (n.val != "{" || chain.length > 1 || stage.any FormatCommand.isRedirect) then
        err (core.headD default).pos "use of built-in command in async context"
        break
      res := res ++ (← (if builtin then core else stage).mapM lowerWord) ++ bar.toList
    res := res ++ semi.toList
  return .mk "resolvedCmd" n.val n.pos res

private def atCode (ks : List Code) (i : Nat) : Code := ks[i]?.getD (pure default)

private def rebuild (n : Node) (ks : List Code) : Code := do
  if ks.isEmpty then return n
  return .mk n.tag n.val n.pos (← ks.mapM id)

private def lower (n : Node) (ks : List Code) : Code := do
  match n.tag with
  | "id" => return leaf "id" (← useName n.val n.pos) n.pos
  | "lit" =>
    if n.val == "self" then return leaf "id" (← useSelf n.pos) n.pos
    else return n
  | "let" =>
    let i ← bindName n.val n.pos
    return .mk "assign" "" n.pos [leaf "id" (slot i) n.pos, ← atCode ks 0]
  | "assign" =>
    let l := n.atN 0
    if !(["id", "dot", "index"].contains l.tag) then
      err n.pos "invalid assignment"
      let _ ← atCode ks 1
      return n
    let left ← atCode ks 0
    let target := if left.tag == "dot" then
        Node.mk "index" "" left.pos [left.atN 0, leaf "key" left.val left.pos]
      else left
    return .mk "assign" "" n.pos [target, ← atCode ks 1]
  | "function" => lowerFn n (atCode ks 1)
  | "if" =>
    let cond ← atCode ks 0
    let arms ← ks.tail.mapM (inScope false)
    return .mk "if" "" n.pos (cond :: arms)
  | "while" =>
    let cond ← atCode ks 0
    let body ← inScope true (atCode ks 1)
    return .mk "while" "" n.pos [cond, body]
  | "for" =>
    let iter ← atCode ks 0
    inScope true do
      let i ← bindName n.val n.pos
      return .mk "for" (slot i) n.pos [iter, ← atCode ks 1]
  | "try" =>
    let x ← atCode ks 0
    if (← get).parents.isEmpty then err n.pos "try operator outside function"
    return .mk n.tag n.val n.pos [x]
  | "dict" =>
    let mut seen : List String := []
    let mut fields := []
    for (field,k) in n.kids.zip ks do
      if seen.contains field.val then err field.pos ("duplicate key '" ++ field.val ++ "'")
      seen := field.val :: seen
      fields := (← k) :: fields
    return .mk n.tag n.val n.pos fields.reverse
  | "return" =>
    if (← get).parents.isEmpty then err n.pos "return statement outside function"
    rebuild n ks
  | "break" =>
    if (← get).cur.loops == 0 then err n.pos "break statement outside loop"
    return n
  | "cmd" => commandCode n
  | _ => rebuild n ks

def analyze (tree : Node) : String × List Diag :=
  let (body, env) := (FormatLayout.fold lower tree).run { cur := rootFrame }
  if env.diagRev.isEmpty then
    (FormatLayout.render (.mk "program" "" tree.pos [declarations env.cur tree.pos, body]), [])
  else ("", env.diagRev.reverse)

end Hush.Format

