import Std.Data.HashSet.Basic
import Spin.Types
import Spin.RxBase
import Spin.RxParse
namespace Spin.ThemeRegex

open Spin.Types Spin.RxBase

inductive Op where
  | accept
  | consume (pred : Char → Bool) (next : Nat)
  | check (pred : Chars → Nat → Bool) (next : Nat)
  | split (first second : Nat)
  | tag (opening : Bool) (next : Nat)
  deriving Inhabited

structure Regex where
  code : Array Op
  start : Nat
  hasCapture : Bool
  deriving Inhabited

abbrev Buffer := Array Op
abbrev Comp := Nat × Buffer

def inst (buf : Buffer) (op : Op) : Comp := (buf.size,buf.push op)
def branch (prefer : Bool) (a b : Nat) : Op :=
  if prefer then .split a b else .split b a

-- Bound the size before expanding counted repetitions.
def cost : Node → Nat
  | .empty | .lit _ | .anchor _ => 1
  | .seq a b | .alt a b => min 100001 (1 + cost a + cost b)
  | .cap a => 2 + cost a
  | .repeat a lo hi _ => min 100001 ((cost a + 1) * (hi.getD (lo+1)))

def nullable : Node → Bool
  | .empty | .anchor _ => true
  | .lit _ => false
  | .seq a b => nullable a && nullable b
  | .alt a b => nullable a || nullable b
  | .cap a => nullable a
  | .repeat a n _ _ => n == 0 || nullable a

def build (capture : Bool) : Node → Nat → Buffer → Comp
  | .empty, exitPc, buf => (exitPc,buf)
  | .lit p, exitPc, buf => inst buf (.consume p exitPc)
  | .anchor p, exitPc, buf => inst buf (.check p exitPc)
  | .seq a b, exitPc, buf =>
    let (p,buf) := build capture b exitPc buf
    build capture a p buf
  | .alt a b, exitPc, buf =>
    let (p,buf) := build capture a exitPc buf
    let (q,buf) := build capture b exitPc buf
    inst buf (.split p q)
  | .cap a, exitPc, buf =>
    if !capture then build capture a exitPc buf else
      let (q,buf) := inst buf (.tag false exitPc)
      let (p,buf) := build capture a q buf
      inst buf (.tag true p)
  | .repeat a lo hi greedy, exitPc, buf => Id.run do
    let mut acc := (exitPc,buf)
    match hi with
    | none =>
      let fork := buf.size
      let (p,arr) := build capture a fork (buf.push .accept)
      let arr := arr.setIfInBounds fork (branch greedy p exitPc)
      acc := if lo == 0 && nullable a then inst arr (branch greedy p exitPc) else (fork,arr)
    | some bound =>
      for _ in [0:(bound-lo)] do
        let (p,b) := build capture a acc.1 acc.2
        acc := inst b (branch greedy p acc.1)
    for _ in [0:lo] do
      acc := build capture a acc.1 acc.2
    return acc

def compile (pat : String) : Except String Regex := do
  let (n,caps) ← Spin.RxParse.parse pat
  if cost n > 100000 then
    throw "Error:   × Regex error: Compiled regex exceeds size limit of 10485760 bytes.\n  ╰─▶ Compiled regex exceeds size limit of 10485760 bytes.\n  help: Verify that your regex pattern is valid.\n\n"
  let (p,buf) := build (caps == 1) n 0 #[.accept]
  return ⟨buf,p,caps == 1⟩

structure Thread where
  pc : Nat
  pos : Nat
  left : Nat := 0
  right : Option Nat := none
  deriving Inhabited

abbrev Seen := Std.HashSet Nat

-- Leftmost-first ordered NFA search. A state (pc,pos) need not be re-explored:
-- capture registers only affect paint spans and cannot affect acceptance.
def runThread (r : Regex) (s : Chars) : Nat → List Thread → Seen → Option Thread × Seen
  | 0, _, seen => (none,seen)
  | _+1, [], seen => (none,seen)
  | n+1, t :: ts, seen =>
    let key := t.pos * r.code.size + t.pc
    if seen.contains key then runThread r s n ts seen else
    let seen := seen.insert key
    match r.code[t.pc]?.getD .accept with
    | .accept => (some t,seen)
    | .consume p q =>
      let todo := if t.pos < s.size && p (atC s t.pos) then {t with pc := q, pos := t.pos+1} :: ts else ts
      runThread r s n todo seen
    | .check p q => runThread r s n (if p s t.pos then {t with pc := q} :: ts else ts) seen
    | .split p q => runThread r s n ({t with pc := p} :: {t with pc := q} :: ts) seen
    | .tag true q => runThread r s n ({t with pc := q, left := t.pos} :: ts) seen
    | .tag false q => runThread r s n ({t with pc := q, right := some t.pos} :: ts) seen

def plain (rev : Run) (st : String) : Run :=
  if st.isEmpty then rev else match rev with
  | .plain x :: tail => .plain (x ++ st) :: tail
  | _ => .plain st :: rev

def piece (rev : Run) (code st : String) : Run :=
  if code.isEmpty then plain rev st else .atom code st :: rev

def scanRx (r : Regex) (color : String) (s : Chars) :
    Nat → Nat → Nat → Option Nat → Seen → Run → Run
  | 0, _, base, _, _, acc => (plain acc (sub s base s.size)).reverse
  | n+1, i, base, last, seen, acc =>
    if i > s.size then (plain acc (sub s base s.size)).reverse else
    let fuel := 2*r.code.size*(s.size+1-i)+2
    let (found,seen) := runThread r s fuel [{pc := r.start, pos := i}] seen
    match found with
    | none => scanRx r color s n (i+1) base last seen acc
    | some t =>
      if last == some i && t.pos == i then scanRx r color s n (i+1) base last {} acc else
      let acc := plain acc (sub s base i)
      let acc := if !r.hasCapture then piece acc color (sub s i t.pos) else
        match t.right with
        | none => acc
        | some j =>
          let acc := plain acc (sub s i t.left)
          let acc := piece acc color (sub s t.left j)
          plain acc (sub s j t.pos)
      scanRx r color s n (if i < t.pos then t.pos else i+1) t.pos (some t.pos) {} acc

def scanLine (r : Regex) (color : String) (line : String) : Run :=
  if line.isEmpty then [] else
    let s := line.toList.toArray
    scanRx r color s (s.size+2) 0 0 none {} []

abbrev Rules := List (String × Regex)

def prepare (opts : Options) : Except String Rules :=
  ((opts.highlights.filter fun p => p.1.startsWith "regex:").mapM fun (c,p) => do
    let re ← compile p
    return ((c.drop 6).toString,re))

def applyPrepared (rules : Rules) (r : Run) : Run :=
  rules.foldl (fun acc (code,re) => plainMap (scanLine re code) acc) r

def apply (opts : Options) (r : Run) : Run :=
  applyPrepared ((prepare opts).toOption.getD []) r

end Spin.ThemeRegex

