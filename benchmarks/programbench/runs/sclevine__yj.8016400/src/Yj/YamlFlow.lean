import Yj.Types
import Yj.YamlScalar
import Yj.YamlScan
namespace Yj.YamlFlow
open Yj.Types Yj.YamlScalar Yj.YamlScan

structure Datum where
  v : Val := .null
  mergeKey : Bool := false
  mass : Nat := 1
  deriving Inhabited

structure Anchor where
  name : String
  id : Nat
  data : Option Datum

structure St where
  pos : Cur
  opts : Opts
  handles : Handles := []
  anchors : List Anchor := []
  serial : Nat := 0
  expanded : Nat := 0
  inputLen : Nat := 0

abbrev M := StateT St (Except String)
def liftE {α : Type} : Except String α → M α
  | .ok v => pure v | .error s => throw s
def pos : M Cur := return (← get).pos
def putPos (c : Cur) : M Unit := modify fun st => {st with pos := c}

def makeScalar (s tag : String) (plain : Bool) : M Datum := do
  let x ← liftE (scalar s tag plain)
  return ⟨x, s == "<<" && (tag == "!!merge" || (plain && (tag == "" || tag == "!"))),1⟩

def beginAnchor (name : Option String) : M (Option Nat) := do
  let some a := name | return none
  let st ← get
  let id := st.serial+1
  set {st with serial := id, anchors := ⟨a,id,none⟩ :: st.anchors.filter (fun k => k.name != a)}
  return some id

def closeAnchor (token : Option Nat) (d : Datum) : M Datum := do
  if let some id := token then
    modify fun st => {st with anchors := st.anchors.map (fun a =>
      if a.id == id then {a with data := some d} else a)}
  return d

def getAlias (c : Cur) : M Datum := do
  let (name,d) ← liftE (nameToken c)
  let st ← get
  let some a := st.anchors.find? (·.name == name) |
    throw ("Error parsing YAML: yaml: unknown anchor '" ++ name ++ "' referenced")
  let some value := a.data |
    throw ("Error parsing YAML: anchor '" ++ name ++ "' value contains itself")
  let n := st.expanded + value.mass
  if n > 1000000 && n > 10 * st.inputLen then throw "Error parsing YAML: yaml: document contains excessive aliasing"
  set {st with pos := d, expanded := n}
  return value

def propsAt (flow : Bool) (init : Props := {}) : M Props := do
  let (p,c) ← liftE (getProps (← get).handles flow 2 (← pos) init)
  putPos c
  return p

def packArray (rev : List Val) (mass : Nat) : Datum := ⟨.arr rev.reverse,false,mass+1⟩
abbrev Entries := List (String × Val)
def packMap (rev : Entries) (mass : Nat) : Datum := ⟨.obj rev.reverse,false,mass+1⟩

def mergeOne (rev : Entries) : Val → M Entries
  | .obj xs => pure (xs.reverse ++ rev.filter (fun (k,_) => !xs.any (fun e => e.1 == k)))
  | .arr [] => pure rev
  | _ => throw "Error parsing YAML: map merge requires map or sequence of maps as the value"

def insertPair (rev : Entries) (key val : Datum) : M Entries := do
  if key.mergeKey then
    mergeOne rev val.v
  else
    return (keyString (← get).opts key.v, val.v) :: rev

def bareToken (c : Cur) (flow : Bool) : M Unit := do
  if c.xs.head?.any (fun h => h == '\t' || h == '@' || h == '`' || h == '%') then throw (tokenError c)
  if flow && (c.xs.head? == some '|' || c.xs.head? == some '>') then throw (tokenError c)
  throw (errorAt c "did not find expected node content")

def flowSpace : M Cur := do
  let d := skip (← pos) true
  putPos d
  return d

def isEmptyTerm (c : Cur) (flow : Bool) : Bool :=
  inlineEnd c || marker c || indic c ':' flow || (flow && c.xs.head?.any (fun h => h == ',' || h == ']' || h == '}'))

mutual

def inlineNode : Nat → Cfg → Props → M Datum
  | 0,_,_ => throw tooDeep
  | f+1,cfg,init => do
    let p ← propsAt cfg.flow init
    let token ← beginAnchor p.anchor
    let c ← pos
    let d ← (do
      if (p.anchor.isSome || p.tag != "") && isEmptyTerm c cfg.flow then
        makeScalar "" p.tag true
      else match c.xs.head? with
      | some '[' =>
        putPos (skip (adv c) true)
        flowSeq f c.line [] 0
      | some '{' =>
        putPos (skip (adv c) true)
        flowMap f c.line [] 0
      | some '*' =>
        if p.tag != "" || p.anchor.isSome then throw (errorAt c "did not find expected node content")
        getAlias c
      | some '"' | some '\'' =>
        let (s,e) ← liftE (quoted (f+1) c)
        putPos e
        makeScalar s p.tag false
      | _ =>
        if !plainStart c cfg.flow || marker c then
          bareToken c cfg.flow
          throw (errorAt c "did not find expected node content")
        let (s,e) ← liftE (plainLines cfg c (f+1) c [])
        putPos e
        makeScalar s p.tag true : M Datum)
    closeAnchor token d

def flowSeq : Nat → Nat → List Val → Nat → M Datum
  | 0,_,_,_ => throw tooDeep
  | f+1,start,rev,mass => do
    let c ← pos
    if c.xs.head? == some ']' then
      putPos (adv c)
      return packArray rev mass
    let explicitKey := indic c '?' true
    if explicitKey then putPos (skip (adv c) true)
    let k ← pos
    let cfg : Cfg := {flow := true}
    if indic k ':' true then throw (errorAt k (if explicitKey then "did not find expected ',' or ']'" else "did not find expected node content"))
    let key ← if (explicitKey && isEmptyTerm k true) then pure ({} : Datum)
      else inlineNode f cfg {}
    let d ← flowSpace
    let colonHere := d.xs.head? == some ':'
    let val ← if colonHere || explicitKey then do
        let v ← if colonHere then do
          let e := skip (adv d) true
          putPos e
          if e.xs.head? == some ']' || e.xs.head? == some ',' then pure ({} : Datum)
          else inlineNode f cfg {}
          else pure ({} : Datum)
        let pairs ← insertPair [] key v
        pure (packMap pairs (key.mass+v.mass))
      else pure key
    let e ← flowSpace
    let rev := val.v :: rev
    let mass := mass+val.mass
    match e.xs.head? with
    | some ']' => putPos (adv e); return packArray rev mass
    | some ',' => putPos (skip (adv e) true); flowSeq f start rev mass
    | _ => throw (errorAt e "did not find expected ',' or ']'" false start)

def flowMap : Nat → Nat → Entries → Nat → M Datum
  | 0,_,_,_ => throw tooDeep
  | f+1,start,rev,mass => do
    let c ← pos
    if c.xs.head? == some '}' then
      putPos (adv c)
      return packMap rev mass
    let explicitKey := indic c '?' true
    if explicitKey then putPos (skip (adv c) true)
    let e ← pos
    let cfg : Cfg := {flow := true}
    if indic e ':' true && !explicitKey then throw (errorAt e "did not find expected node content")
    let key ← if (explicitKey && isEmptyTerm e true) then pure ({} : Datum)
      else inlineNode f cfg {}
    let d ← flowSpace
    let value ← if d.xs.head? == some ':' then do
        let e := skip (adv d) true
        putPos e
        if e.xs.head? == some '}' || e.xs.head? == some ',' then pure ({} : Datum)
        else inlineNode f cfg {}
      else pure ({} : Datum)
    let rev ← insertPair rev key value
    let mass := mass+key.mass+value.mass
    let e ← flowSpace
    match e.xs.head? with
    | some '}' => putPos (adv e); return packMap rev mass
    | some ',' => putPos (skip (adv e) true); flowMap f start rev mass
    | _ => throw (errorAt e "did not find expected ',' or '}'" false start)

end

end Yj.YamlFlow
