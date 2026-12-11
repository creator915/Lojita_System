import Jq.Types
namespace Jq.Core
open Jq.Types

abbrev Vars := List (String × J)

inductive Closure where
  | fn (name : String) (params : List F) (body : F) (vars : Vars)
      (outer : List Closure) (filterArg : Bool)

structure Context where
  vars : Vars := []
  defs : List Closure := []
  env : J := .obj []
  metadata : Vars := []
  source : String := ""
  origin : String := "/work"
  libs : List String := ["~/.jq","$ORIGIN/../lib/jq","$ORIGIN/../lib"]
  now : J := .num "0"
  cap : Nat := 100000
  track : Bool := false

def Context.plain (c : Context) := { c with track := false }
def Context.extend (c : Context) (name : String) (val : J) :=
  { c with vars := (name,val) :: c.vars }

structure World where
  pending : List Input := []
  file : String := ""
  line : Nat := 0
  log : String := ""
  err : Option J := none
  halt : Option Nat := none
  label : String := ""
  deriving Inhabited

def World.stopped (w : World) := w.err.isSome || w.halt.isSome || !w.label.isEmpty
def World.resumeW (w : World) := { w with err := none, halt := none, label := "" }

abbrev Step := World → List J × World
abbrev Eval := Context → F → J → Step

def emit (xs : List J) : Step := fun w => (xs,w)
def one (x : J) : Step := emit [x]
def failVal (x : J) : Step := fun w => ([],{ w with err := some x })
def failMsg (s : String) := failVal (.str s)
def liftJ : Except String J → Step
  | .ok v => one v
  | .error e => failMsg e
def liftMany : Except String (List J) → Step
  | .ok vs => emit vs
  | .error e => failMsg e

def runMany {α : Type} (xs : List α) (f : α → Step) : Step := fun w => Id.run do
  let mut rev := []
  let mut st := w
  for x in xs do
    if st.stopped then break
    let (out,w') := f x st
    rev := out.reverse ++ rev
    st := w'
  return (rev.reverse, st)

def append (a b : Step) : Step := fun w =>
  let (xs,s) := a w
  if s.stopped then (xs,s)
  else
    let (ys,t) := b s
    (xs ++ ys,t)

def chain (a : Step) (b : J → Step) : Step := fun w =>
  let (xs,s) := a w
  let (ys,t) := runMany xs b s.resumeW
  if t.stopped then (ys,t) else (ys,{t with err := s.err, halt := s.halt, label := s.label})

def collect (a : Step) (b : List J → Step) : Step := fun w =>
  let (xs,s) := a w
  if s.stopped then ([],s) else b xs s

def optional (a : Step) : Step := fun w =>
  let (xs,s) := a w
  (xs,{s with err := none})

def limitTo (n : Nat) (a : Step) : Step := fun w =>
  if n == 0 then ([],w) else
    let (xs,s) := a w
    if xs.length < n then (xs,s) else (xs.take n,s.resumeW)

def evalArgs (ev : Eval) (c : Context) (input : J) (args : List F)
    (cont : List J → Step) : Step :=
  (args.foldl (fun (k : List J → Step) f => fun vs =>
    chain (ev c.plain f input) fun v => k (v :: vs)) cont) []

def builtins : List String :=
  "have_literal_numbers/0 have_decnum/0 input_line_number/0 input_filename/0 now/0 localtime/0 gmtime/0 mktime/0 strflocaltime/1 strftime/1 strptime/1 stderr/0 debug/0 input/0 modulemeta/0 get_jq_origin/0 get_prog_origin/0 get_search_list/0 halt_error/1 halt/0 env/0 format/1 error/0 max/0 min/0 bsearch/1 unique/0 sort/0 nan/0 infinite/0 isnormal/0 isnan/0 isinfinite/0 type/0 utf8bytelength/0 length/0 contains/1 has/1 delpaths/1 getpath/1 setpath/2 rtrim/0 ltrim/0 trim/0 implode/0 explode/0 split/1 endswith/1 startswith/1 keys_unsorted/0 keys/0 tostring/0 toboolean/0 tonumber/0 fromjson/0 tojson/0 lgamma_r/0 frexp/0 modf/0 ldexp/2 trunc/0 significand/0 scalbln/2 scalb/2 round/0 rint/0 nexttoward/2 nextafter/2 nearbyint/0 logb/0 log1p/0 lgamma/0 gamma/0 fmod/2 fmin/2 fmax/2 fma/3 fdim/2 fabs/0 expm1/0 exp10/0 erfc/0 erf/0 drem/2 copysign/2 ceil/0 yn/2 jn/2 y1/0 y0/0 tgamma/0 tanh/0 tan/0 sqrt/0 sinh/0 sin/0 remainder/2 pow/2 log2/0 log10/0 log/0 j1/0 j0/0 hypot/2 floor/0 exp2/0 exp/0 cosh/0 cos/0 cbrt/0 atanh/0 atan2/2 atan/0 asinh/0 asin/0 acosh/0 acos/0 empty/0 not/0 path/1 last/1 range/2 halt_error/0 error/1 map/1 select/1 sort_by/1 group_by/1 unique_by/1 max_by/1 min_by/1 add/1 add/0 del/1 abs/0 map_values/1 recurse/1 recurse/2 recurse/0 to_entries/0 from_entries/0 with_entries/1 reverse/0 indices/1 index/1 rindex/1 paths/0 paths/1 isfinite/0 arrays/0 objects/0 iterables/0 booleans/0 numbers/0 normals/0 finites/0 strings/0 nulls/0 values/0 scalars/0 join/1 flatten/1 flatten/0 range/1 fromdateiso8601/0 todateiso8601/0 fromdate/0 todate/0 ltrimstr/1 rtrimstr/1 trimstr/1 match/2 match/1 test/2 test/1 capture/2 capture/1 scan/2 scan/1 splits/2 splits/1 split/2 sub/3 sub/2 gsub/3 gsub/2 while/2 until/2 limit/2 skip/2 range/3 first/1 isempty/1 all/2 any/2 all/1 any/1 all/0 any/0 nth/2 first/0 last/0 nth/1 combinations/0 combinations/1 transpose/0 in/1 inside/1 repeat/1 inputs/0 ascii_downcase/0 ascii_upcase/0 truncate_stream/1 fromstream/1 tostream/0 walk/1 pick/1 debug/1 INDEX/2 INDEX/1 JOIN/2 JOIN/3 JOIN/4 IN/1 IN/2 builtins/0".splitOn " "

def keyOf (name : String) (n : Nat) := name ++ "/" ++ toString n

def patternVars (f : F) : List String :=
  match f.tag with
  | "var" => [f.s]
  | "array" | "obj" | "pair" | "bin" =>
    (List.range 32).foldl (fun (cb : F → List String) _ =>
      fun x => if x.tag == "var" then [x.s] else x.xs.flatMap cb)
      (fun _ => []) f
  | _ => []

def inspect (fuel : Nat) (vars defs : List String) (f : F) : List (Nat × String × String) :=
  match fuel with
  | 0 => []
  | n+1 =>
    let loop := inspect n
    let go := loop vars defs
    let xs := f.xs
    match f.tag with
    | "var" | "break" =>
      let v := "$" ++ f.s
      if vars.contains f.s then [] else if f.tag == "break" then
        [(f.pos, "break " ++ v, "$*label-" ++ f.s ++ " is not defined")]
      else [(f.pos, v, v ++ " is not defined")]
    | "call" =>
      let k := keyOf f.s xs.length
      if defs.contains k || builtins.contains k then xs.flatMap go
      else [(f.pos, f.s, k ++ " is not defined")]
    | "def" =>
      let ps := xs.take (xs.length - 2)
      let ds := keyOf f.s ps.length :: defs
      let vs := ps.filter (·.tag == "var") |>.map F.s
      let fs := ps.filter (·.tag != "var") |>.map fun a => keyOf a.s 0
      loop (vs ++ vars) (fs ++ ds) (f.atN ps.length) ++ loop vars ds (f.atN (ps.length+1))
    | "label" => loop (f.s :: vars) defs (f.atN 0)
    | "as" | "foreach" | "reduce" =>
      let vs := patternVars (f.atN 1) ++ vars
      let start := if f.tag == "as" then 2 else 3
      go (f.atN 0) ++ (if start == 3 then go (f.atN 2) else []) ++
        (xs.drop start).flatMap (loop vs defs)
    | _ => xs.flatMap go

def diag (source file : String) (pos : Nat) (token msg : String) : String :=
  let lines := (source.take pos).toString.splitOn "\n"
  let col := (lines.getLast?.getD "").length
  let line := (source.splitOn "\n")[lines.length - 1]?.getD ""
  let rep (c : Char) (n : Nat) := String.ofList (List.replicate n c)
  "jq: error: " ++ msg ++ " at " ++ file ++ ", line " ++ toString lines.length ++
  ", column " ++ toString (col+1) ++ ":\n    " ++ line ++ "\n    " ++
  rep ' ' col ++ rep '^' token.length ++ "\n"

def checkFilter (source file : String) (vars : Vars) (f : F) (defs : List Closure := []) : String :=
  let names := defs.map fun | .fn name ps _ _ _ _ => keyOf name ps.length
  let errs := inspect 512 (vars.map Prod.fst) names f
  if errs.isEmpty then "" else
    String.join (errs.map fun (p,t,m) => diag source file p t m) ++
    "jq: " ++ toString errs.length ++ " compile error" ++ (if errs.length == 1 then "" else "s") ++ "\n"

end Jq.Core
