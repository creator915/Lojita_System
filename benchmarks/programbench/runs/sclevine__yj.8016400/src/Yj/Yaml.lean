import Yj.Types
import Yj.YamlScalar
import Yj.YamlScan
import Yj.YamlFlow
namespace Yj.Yaml
open Yj.Types Yj.YamlScalar Yj.YamlScan Yj.YamlFlow

def finishLine : M Unit := do
  let e := skipH (← pos)
  if !inlineEnd e then
    if indic e ':' then throw (errorAt e "mapping values are not allowed in this context" true)
    if indic e '-' then throw (errorAt e "block sequence entries are not allowed in this context" true)
    if e.xs.head? == some '@' || e.xs.head? == some '`' then throw (tokenError e)
    throw (errorAt e "did not find expected key")
  putPos (skip e)

def fits (parent : Option Nat) (indentlessOK : Bool) (d : Cur) : Bool :=
  !atEnd d && match parent with
    | none => true
    | some n => d.col > n || (indentlessOK && d.col == n && indic d '-')

mutual

-- A block parser always leaves the cursor at the next unconsumed significant line.
def blockNode : Nat → Option Nat → Bool → Bool → String → M Datum
  | 0,_,_,_,_ => throw tooDeep
  | f+1,parent,allowBlock,indentless,tag => do
    let c ← pos
    if c.xs.head? == some '\t' then throw (tokenError c)
    if allowBlock && indic c '-' then return ← blockSeq f c indentless [] 0
    if allowBlock && isMap c then return ← blockMap f c [] 0
    let p ← propsAt false {tag := tag}
    let token ← beginAnchor p.anchor
    let d ← pos
    let value ← (do
      if inlineEnd d then
        let e := skip d
        putPos e
        if fits parent indentless e then
          blockNode f parent true (parent == some e.col) p.tag
        else makeScalar "" p.tag true
      else if d.xs.head? == some '|' || d.xs.head? == some '>' then
        let (s,e) ← liftE (blockScalar (f+1) parent d)
        putPos (skip e)
        makeScalar s p.tag false
      else if d.xs.head? == some '!' || d.xs.head? == some '&' ||
          (d.xs.head? == some '*' && (p.anchor.isSome || p.tag != "")) then
        throw (errorAt d "did not find expected node content")
      else if indic d '-' then throw (errorAt d "block sequence entries are not allowed in this context" true)
      else if isMap d then
        if indic d '?' then throw (errorAt d "mapping keys are not allowed in this context" true)
        throw (errorAt d "mapping values are not allowed in this context" true)
      else
        let req := parent.map (·+1)
        let v ← inlineNode f {minIndent := req.getD 0} {tag := p.tag}
        finishLine
        return v : M Datum)
    closeAnchor token value

-- Immediately after '-' and '?' compact block collections are permitted. After
-- ':' a sequence can instead begin flush with its key, on the following line.
def afterIndicator : Nat → Cur → Bool → Bool → M Datum
  | 0,_,_,_ => throw tooDeep
  | f+1,c,compact,indentlessOK => do
    let d := skipH (adv c)
    if inlineEnd d then
      let e := skip d
      putPos e
      if e.xs.head? == some '\t' then throw (tokenError e)
      if fits (some c.col) indentlessOK e then
        blockNode f (some c.col) true (c.col == e.col) ""
      else return {}
    else
      putPos d
      blockNode f (some c.col) compact indentlessOK ""

def blockSeq : Nat → Cur → Bool → List Val → Nat → M Datum
  | 0,_,_,_,_ => throw tooDeep
  | f+1,start,indentless,rev,mass => do
    let c ← pos
    if atEnd c || c.col < start.col then return packArray rev mass
    if c.xs.head? == some '\t' then throw (tokenError c)
    if c.col == start.col && indic c '-' then
      let v ← afterIndicator f c true false
      blockSeq f start indentless (v.v :: rev) (mass+v.mass)
    else if indentless && c.col == start.col then return packArray rev mass
    else throw (errorAt c "did not find expected '-' indicator" false start.line)

def blockMap : Nat → Cur → Entries → Nat → M Datum
  | 0,_,_,_ => throw tooDeep
  | f+1,start,rev,mass => do
    let c ← pos
    if atEnd c || c.col < start.col then return packMap rev mass
    if c.xs.head? == some '\t' then throw (tokenError c)
    if c.col != start.col then throw (errorAt c "did not find expected key" false start.line)
    let expl := indic c '?'
    if !expl && !isMap c then
      if plainStart c false then
        throw (errorAt c "could not find expected ':'" true)
      throw (errorAt c "did not find expected key" false start.line)
    if !expl && indic c ':' then throw (errorAt c "did not find expected key" false start.line)
    let key ← if expl then afterIndicator f c true true
      else if indic c ':' then pure ({} : Datum)
      else inlineNode f {multi := false} {}
    let d := skipH (← pos)
    let hasVal := indic d ':' && (!expl || d.col == start.col)
    if !hasVal && !expl then throw (errorAt d "could not find expected ':'" true c.line)
    let value ← if hasVal then do
        let h := skipH (adv d)
        if inlineEnd h then
          let e := skip h
          putPos e
          if e.xs.head? == some '\t' then throw (tokenError e)
          if fits (some start.col) true e then
            blockNode f (some start.col) true (e.col == start.col) ""
          else pure ({} : Datum)
        else
          putPos h
          blockNode f (some start.col) false true ""
      else pure ({} : Datum)
    let rev ← insertPair rev key value
    blockMap f start rev (mass+key.mass+value.mass)

end

def readDirectives : Nat → Bool → M Bool
  | 0,_ => throw tooDeep
  | f+1,version => do
    let c ← pos
    if c.col != 0 || c.xs.head? != some '%' then return false
    let words := ((String.ofList (c.xs.takeWhile (!lineBreak ·))).replace "\t" " ").splitOn " "
    let ws := ((words.filter (· != "")).takeWhile (!·.startsWith "#"))
    let mut ver := version
    match ws with
    | ["%YAML",num] =>
      if ver then throw (errorAt c "found duplicate %YAML directive")
      if num != "1.1" then throw (errorAt c "found incompatible YAML document")
      ver := true
    | ["%TAG",h,url] =>
      let st ← get
      if !h.startsWith "!" || (h != "!" && !h.endsWith "!") then
        throw (errorAt c "did not find expected '!'")
      if st.handles.any (fun p => p.1 == h) then throw (errorAt c "found duplicate %TAG directive")
      let some url := decodeUri url | throw (errorAt c "did not find URI escaped octet" true)
      set {st with handles := (h,url) :: st.handles}
    | "%YAML" :: _ => throw (errorAt c "did not find expected version number" true)
    | "%TAG" :: _ => throw (errorAt c "did not find expected tag URI" true)
    | _ => throw (errorAt c "found unknown directive name" true)
    putPos (skip (adv (skipLine c)))
    let _ ← readDirectives f ver
    return true

def firstDoc (fuel : Nat) : M Val := do
  putPos (skip (← pos))
  let hasDirectives ← readDirectives fuel false
  let start ← pos
  if hasDirectives && !docStart start then
    throw (errorAt start "did not find expected <document start>")
  if start.xs.isEmpty then return .absent
  if docEnd start then throw (errorAt start "did not find expected node content")
  if docStart start then
    let e := skip (skipH (across start 3))
    putPos e
    if atEnd e then return .null
  let root ← blockNode fuel none true false ""
  return root.v

def printable (c : Char) : Bool :=
  let n := c.toNat
  n == 9 || n == 10 || n == 13 || (n >= 32 && n < 127) || n == 0x85 ||
    (n >= 0xa0 && n != 0xfffe && n != 0xffff)

def parse (opts : Opts) (s : String) : Except String Val := do
  let s := (s.replace "\r\n" "\n").replace "\r" "\n"
  let s := (s.replace (String.singleton (Char.ofNat 0x85)) "\n")
  let xs := s.toList
  let xs := if xs.head? == some (Char.ofNat 0xfeff) then xs.drop 1 else xs
  if !xs.all printable then throw "Error parsing YAML: yaml: control characters are not allowed"
  let len := xs.length
  let (v,_) ← (firstDoc (3*len+32)).run {pos := ⟨xs,0,0⟩, opts := opts, inputLen := len}
  return v

end Yj.Yaml
