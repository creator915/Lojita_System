import Jq.Types
import Jq.Core
import Jq.Ops
import Jq.Json
import Jq.Paths
import Jq.Regex
import Jq.Strings
import Jq.Builtin
namespace Jq.Higher
open Jq.Types Jq.Core

open Jq.Ops Jq.Paths Jq.Builtin

def walk (ev : Eval) (c : Context) (f : F) (fuel : Nat) (x : J) : Step :=
  match fuel with
  | 0 => emit []
  | n+1 =>
    let recChild := walk ev c f n
    let rebuild :=
      match x with
      | .arr xs => collect (runMany xs recChild) fun vs => one (.arr vs)
      | .obj fields => fun w => Id.run do
        let mut rev := []
        let mut st := w
        for (k,v) in fields do
          let (vs,s) := recChild v st
          if s.stopped then return ([],s)
          st := s
          if let a :: _ := vs then rev := (k,a) :: rev
        return ([J.obj rev.reverse],st)
      | _ => one x
    chain rebuild (ev c f)

def loopGen (ev : Eval) (c : Context) (name : String) (a b : F) (x : J) : Step := fun w => Id.run do
  let mut todo := [x]
  let mut rev := []
  let mut count := 0
  let mut st := w
  for _ in [:max 100000 c.cap] do
    if count >= c.cap || st.stopped then break
    let v :: rest := todo | break
    todo := rest
    let mut ok := true
    if name == "while" || name == "until" || (name == "recurse" && !b.tag.isEmpty) then
      let test := if name == "recurse" then b else a
      let (preds,s) := ev c test v st
      st := s
      if st.stopped then break
      ok := preds.any J.truth
    if name == "until" && ok then
      rev := v :: rev
      count := count + 1
      continue
    if name == "repeat" then
      let (vs,s) := ev c a v st
      st := s
      if vs.isEmpty then break
      count := count + vs.length
      rev := vs.reverse ++ rev
      todo := v :: rest
    else if ok || name == "until" then
      if name != "until" then
        rev := v :: rev
        count := count+1
        if count >= c.cap then break
      let step := if name == "recurse" then a else b
      let (vs,s) := ev c step v st
      st := s
      todo := vs ++ rest
  return (rev.reverse.take c.cap,st)

def trackedRecurse (ev : Eval) (c : Context) (step condF : F) (fuel : Nat)
    (path : List J) (v : J) : Step :=
  match fuel with
  | 0 => emit []
  | n+1 =>
    let ok := if condF.tag.isEmpty then one (.bool true) else ev c.plain condF v
    chain ok fun pred =>
      if !pred.truth then emit [] else
      let more := chain (ev c step v) fun sub =>
        resolve v sub fun child =>
          trackedRecurse ev c step condF n (path ++ sub.items) child
      append (one (.arr path)) more

def quantified (ev : Eval) (c : Context) (f : F) (x : J) : Step := fun w => Id.run do
  let any := f.s == "any"
  let pred := f.xs.getLast?.getD (node "id")
  let gen := if f.xs.length == 2 then ev c (f.atN 0) x else iterate x
  let (vs,s) := gen w
  let mut st := s.resumeW
  for v in vs do
    let (bs,u) := ev c pred v st
    st := u
    if bs.any (fun b => b.truth == any) then return ([J.bool any],u.resumeW)
    if u.stopped then return ([],u)
  if s.stopped then return ([],s)
  return ([J.bool (!any)],st)

def sortBy (ev : Eval) (c : Context) (name : String) (key : F) (x : J) : Step :=
  if x.kind != "array" then sortError name x else
  let keysOf (v : J) := collect (ev c key v) fun ks => one (.arr ks)
  collect (runMany x.items keysOf) fun ks => one (sorting name (ks.zip x.items))

def makeIndex (ev : Eval) (c : Context) (x : J) (fs : List F) : Step :=
  let gen := if fs.length > 1 then ev c (fs.headD default) x else iterate x
  let key := fs.getLast?.getD default
  collect gen fun vs => fun w => Id.run do
    let mut st := w
    let mut obj := J.obj []
    for v in vs do
      let (ks,s) := ev c key v st
      st := s
      if st.stopped then return ([],st)
      for k in ks do obj := obj.put (rawText k) v
    return ([obj],st)

def joinIndex (ev : Eval) (c : Context) (x : J) (f : F) : Step :=
  let n := f.xs.length
  let gen := if n == 2 then iterate x else ev c (f.atN 1) x
  let key := if n == 2 then f.atN 1 else f.atN 2
  let combine := if n == 4 then f.atN 3 else node "id"
  chain (ev c (f.atN 0) x) fun dict =>
    let results := chain gen fun v =>
      chain (ev c key v) fun k =>
        chain (liftJ (index dict k)) fun y => ev c combine (.arr [v,y])
    if n == 2 then collect results fun vs => one (.arr vs) else results

def pathBuiltin (ev : Eval) (c : Context) (name : String) (a : F) (x : J) : Step :=
  let gen := ev {c with track := true} a x
  match name with
  | "path" => gen
  | "paths" =>
    let ps := pathsWith 512 x
    if a.tag.isEmpty then emit (ps.map (J.arr ∘ Prod.fst))
    else runMany ps fun (p,v) =>
      chain (ev c a v) fun b => if b.truth then one (.arr p) else emit []
  | "del" => collect gen fun paths => liftJ (delPaths x paths)
  | "map_values" => change ev c x ((children x).map fun kv => .arr [kv.1]) a
  | _ => collect gen fun paths =>
    liftJ (paths.foldlM (fun acc p => do setPath acc p (← getPath x p)) .null)

def truncateStream (x : J) (item : J) : Step :=
  let key := item.items.headD .null
  let n := (toInt x).toNat
  if key.items.length <= n then emit []
  else one (.arr (.arr (key.items.drop n) :: item.items.tail))

def substitute (ev : Eval) (c : Context) (f : F) (x : J) : Step :=
  let flags := if f.xs.length == 3 then f.atN 2 else lit .null
  chain (ev c flags x) fun fl =>
    chain (ev c (f.atN 0) x) fun pattern => fun w =>
      let repl := fun obj =>
        let (vs,st) := ev c (f.atN 1) obj w
        match st.err with
        | some e => Except.error (rawText e)
        | none => Except.ok vs
      liftMany (Jq.Regex.substitute (f.s == "gsub") x pattern fl repl) w

def takeGen (ev : Eval) (c : Context) (f : F) (x : J) : Step :=
  let name := f.s
  let a := f.atN 0
  let b := f.atN 1
  if name == "first" || name == "isempty" then
    let gen := limitTo 1 (ev {c with cap := 1} a x)
    if name == "first" then gen else collect gen fun vs => one (.bool vs.isEmpty)
  else if name == "last" then collect (ev c a x) fun vs => emit vs.getLast?.toList
  else chain (ev c.plain a x) fun k =>
    let i := toInt k
    let n := i.toNat
    if name == "nth" && i < 0 then failMsg "nth doesn't support negative indices"
    else if name == "skip" then fun w =>
      let (xs,s) := ev c b x w
      (xs.drop n,s)
    else if name == "nth" then
      collect (limitTo (n+1) (ev {c with cap := n+1} b x)) fun vs => emit vs[n]?.toList
    else limitTo n (ev {c with cap := n} b x)

def higher (ev : Eval) (c : Context) (f : F) (x : J) : Step :=
  let name := f.s
  let a := f.atN 0
  let b := f.atN 1
  let n := f.xs.length
  let noTrack := c.plain
  let gen := ev noTrack a x
  let pass := one (if c.track then .arr [] else x)
  let ordinary := evalArgs ev c x f.xs (simple c name x)
  match name with
  | "select" => chain gen fun v => if v.truth then pass else emit []
  | "map" => collect (chain (iterate x) (ev noTrack a)) fun vs => one (.arr vs)
  | "map_values" | "pick" | "path" | "paths" | "del" => pathBuiltin ev noTrack name a x
  | "getpath" =>
    if c.track then chain gen fun k => chain (liftJ (getPath x k)) fun _ => one k
    else ordinary
  | "with_entries" =>
    chain (liftJ (entries x)) fun obj =>
      collect (runMany obj.items (ev noTrack a)) fun vs => liftJ (fromEntries (.arr vs))
  | "any" | "all" => quantified ev noTrack f x
  | "group_by" | "sort_by" | "unique_by" | "max_by" | "min_by" => sortBy ev noTrack name a x
  | "add" => if n == 0 then ordinary else collect gen fun vs => liftJ (addAll vs)
  | "walk" => walk ev noTrack a 512 x
  | "recurse" =>
    if n == 0 then
      let items := ([],x) :: pathsWith 512 x
      emit (items.map fun (p,v) => if c.track then .arr p else v)
    else if c.track then trackedRecurse ev c a b 512 [] x
    else loopGen ev noTrack name a b x
  | "repeat" | "while" | "until" => loopGen ev noTrack name a b x
  | "limit" | "skip" | "first" | "last" | "nth" | "isempty" =>
    if n == 0 || (name == "nth" && n == 1) then
      if c.track then
        let k := if name == "nth" then a else lit (if name == "last" then jint (-1) else jnat 0)
        ev c (node "idx" "" [node "id",k]) x
      else ordinary
    else takeGen ev c f x
  | "sub" | "gsub" => substitute ev noTrack f x
  | "fromstream" => collect gen fun vs => liftMany (fromStream vs)
  | "truncate_stream" => chain gen (truncateStream x)
  | "INDEX" => makeIndex ev noTrack x f.xs
  | "JOIN" => joinIndex ev noTrack x f
  | "IN" =>
    let src := if n == 1 then one x else gen
    let vals := if n == 1 then gen else ev noTrack b x
    collect src fun candidates => collect vals fun vs =>
      one (.bool (candidates.any fun z => vs.any (equal z)))
  | "debug" =>
    if n == 0 then ordinary else collect gen fun vs => fun w =>
      ([x],{w with log := w.log ++ String.join (vs.map (logText true))})
  | _ =>
    if c.track then chain ordinary fun v =>
      if equal v x then pass else failMsg ("Invalid path expression with result " ++ Jq.Json.dump v)
    else ordinary

end Jq.Higher
