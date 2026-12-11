import Xq.CssPattern
import Std.Data.HashSet.Basic
namespace Xq.XRegex

-- CssPattern answers existence queries. Replacement additionally needs ordered
-- alternatives, quantifier priorities and numbered capture spans. Reuse its
-- character classes, escapes, flag and interval grammar for those atoms.
inductive R where
  | eps | one (test : Char → Bool) | atPos (test : Option Char → Option Char → Bool)
  | seq (p q : R) | alt (p q : R) | save (id : Nat) (body : R)
  | many (lo : Nat) (hi : Option Nat) (lazyQ : Bool) (body : R)

structure Frame where
  flags : CssPattern.Flags := {}
  ungreedy : Bool := false
  choices : Option R := none
  chain : R := .eps
  atom : Option R := none
  repeated : Bool := false

def joinR : R → R → R
  | .eps, q => q
  | p, .eps => p
  | p, q => .seq p q

def commit (g : Frame) := g.atom.elim g.chain (joinR g.chain)
def finish (g : Frame) := g.choices.elim (commit g) (fun a => .alt a (commit g))
def push (g : Frame) (p : R) : Frame := {g with chain := commit g, atom := some p, repeated := false}
def message (why frag : String) := "error parsing regexp: " ++ why ++ ": " ++ String.singleton (Char.ofNat 96) ++ frag ++ String.singleton (Char.ofNat 96)

def quant (g : Frame) (lo : Nat) (hi : Option Nat) (lazyQ : Bool) (op : String) : Except String Frame := do
  let some p := g.atom | throw (message "missing argument to repetition operator" op)
  if g.repeated then throw (message "invalid nested repetition operator" op)
  if lo > 1000 || hi.any (fun h => h < lo || h > 1000) then throw (message "invalid repeat count" op)
  return {g with atom := some (.many lo hi (lazyQ != g.ungreedy) p), repeated := true}

def defaultLazy (old : Bool) (opts : List Char) : Bool :=
  (opts.foldl (fun (u, enable) c =>
    if c == '-' then (u,false) else if c == 'U' then (enable,enable) else (u,enable)) (old,true)).1

def parseR (src : String) : Nat → List Char → Frame → List (Frame × Option Nat) → Nat → Except String (R × Nat)
  | 0, _, _, _, _ => .error (message "expression too large" src)
  | _+1, [], g, stack, n =>
    if stack.isEmpty then .ok (finish g,n) else .error (message "missing closing )" src)
  | k+1, c :: cs, g, stack, n => do
    match c with
    | '(' =>
      if let '?' :: tail := cs then
        let some (f,grouped,rest) := CssPattern.settings g.flags tail
          | throw (message "invalid or unsupported Perl syntax" (.ofList (c :: cs.take 2)))
        let opts := tail.takeWhile fun ch => ['i','m','s','U','-'].contains ch
        let u := defaultLazy g.ungreedy opts
        if grouped then parseR src k rest {flags := f, ungreedy := u} ((g,none)::stack) n
        else parseR src k rest {g with flags := f, ungreedy := u} stack n
      else parseR src k cs {flags := g.flags, ungreedy := g.ungreedy} ((g,some (n+1))::stack) (n+1)
    | ')' =>
      let (outer, cap) :: tail := stack | throw (message "unexpected )" src)
      let p := cap.elim (finish g) (fun id => .save id (finish g))
      parseR src k cs (push outer p) tail n
    | '|' => parseR src k cs {flags := g.flags, ungreedy := g.ungreedy, choices := some (finish g)} stack n
    | '*' | '+' | '?' =>
      let lo := if c == '+' then 1 else 0
      let hi := if c == '?' then some 1 else none
      let g' ← quant g lo hi (cs.head? == some '?') (.singleton c)
      parseR src k (CssPattern.lazyTail cs) g' stack n
    | '{' =>
      if let some ((lo,hi),tail) := CssPattern.interval cs then
        let op := String.ofList ('{' :: cs.take (cs.length-tail.length))
        let g' ← quant g lo hi (tail.head? == some '?') op
        parseR src k (CssPattern.lazyTail tail) g' stack n
      else parseR src k cs (push g (.one (CssPattern.eqChar g.flags c))) stack n
    | '[' =>
      let neg := cs.head? == some '^'
      let some (test,tail) := CssPattern.classParts g.flags (k+1) (if neg then cs.drop 1 else cs) []
        | throw (message (if cs.contains ']' then "invalid character class range" else "missing closing ]") (.ofList (c::cs)))
      parseR src k tail (push g (.one fun ch => test ch != neg)) stack n
    | '.' => parseR src k cs (push g (.one fun ch => ch != '\n' || g.flags.dotAll)) stack n
    | '^' => parseR src k cs (push g (.atPos fun l _ => l.isNone || (g.flags.lines && l == some '\n'))) stack n
    | '$' => parseR src k cs (push g (.atPos fun _ r => r.isNone || (g.flags.lines && r == some '\n'))) stack n
    | '\\' =>
      let d :: tail := cs | throw "error parsing regexp: trailing backslash at end of expression"
      let p ← match d with
        | 'b' | 'B' => pure (R.atPos fun l r => (l.any CssPattern.word != r.any CssPattern.word) == (d == 'b'))
        | 'A' => pure (.atPos fun l _ => l.isNone)
        | 'z' => pure (.atPos fun _ r => r.isNone)
        | _ =>
          match CssPattern.escape d with
          | some u => pure (.one (CssPattern.unitTest g.flags u))
          | none => throw (message "invalid escape sequence" (.ofList [c,d]))
      parseR src k tail (push g p) stack n
    | _ => parseR src k cs (push g (.one (CssPattern.eqChar g.flags c))) stack n

def parse (s : String) := parseR s (s.length+1) s.toList {} [] 0

def diagnose (s : String) : String :=
  match parse s with | .error e => e | _ => message "invalid regular expression" s

inductive Inst where
  | done | read (p : Char → Bool) (next : Nat)
  | check (p : Option Char → Option Char → Bool) (next : Nat)
  | fork (first second : Nat) | mark (slot next : Nat)

structure Build where
  code : Array Inst := #[.done]
  work : Nat := 0

abbrev Emitter := Nat → Build → Except String (Nat × Build)

def emit (s : Build) (i : Inst) : Nat × Build := (s.code.size, {s with code := s.code.push i})

def budget (f : Emitter) : Emitter := fun next s =>
  if s.work >= 50000 then .error "error parsing regexp: expression too large"
  else f next {s with work := s.work + 1}

def fork (lazyQ : Bool) (body stop : Nat) : Inst :=
  if lazyQ then .fork stop body else .fork body stop

def repeatEmit (f : Emitter) (lo : Nat) (hi : Option Nat) (lazyQ : Bool) : Emitter := fun next s => do
  let mut p := next
  let mut st := s
  match hi with
  | none =>
    let (loopPC,s') := emit st .done
    let (body,s'') ← f loopPC s'
    st := {s'' with code := s''.code.setIfInBounds loopPC (fork lazyQ body next)}
    p := loopPC
  | some h =>
    for _ in [:h-lo] do
      let (body,s') ← f p st
      let (opt,s'') := emit s' (fork lazyQ body p)
      p := opt
      st := s''
  for _ in [:lo] do
    let (body,s') ← f p st
    p := body
    st := s'
  return (p,st)

def lower : R → Emitter
  | .eps => budget fun n s => .ok (n,s)
  | .one f => budget fun n s => .ok (emit s (.read f n))
  | .atPos f => budget fun n s => .ok (emit s (.check f n))
  | .seq p q => budget fun n s => do
    let (m,s') ← lower q n s
    lower p m s'
  | .alt p q => budget fun n s => do
    let (l,s') ← lower p n s
    let (r,s'') ← lower q n s'
    return emit s'' (.fork l r)
  | .save id r => budget fun n s => do
    let (k,s') := emit s (.mark (2*id+1) n)
    let (m,s'') ← lower r k s'
    return emit s'' (.mark (2*id) m)
  | .many lo hi lazyQ r => budget (repeatEmit (lower r) lo hi lazyQ)

structure Prog where
  entry : Nat
  code : Array Inst
  slots : Array (Option Nat)

def compile (s : String) : Except String Prog := do
  let (r,n) ← parse s
  let (pc,b) ← lower r 0 {}
  return ⟨pc,b.code,Array.replicate (2*n+2) none⟩

structure Thread where
  pc : Nat
  start : Nat
  slots : Array (Option Nat)

structure Hit where
  lo : Nat
  hi : Nat
  slots : Array (Option Nat)

-- Worklist order = left alternative first, greedy body before its exit (the
-- reverse for lazy repeats). The first thread at each pc owns its captures.
-- Each pc expands at most once per character boundary, even for nullable loops.
def step (p : Prog) (i : Nat) (l r : Option Char) : Nat → List Thread → Std.HashSet Nat → List Thread → List Thread × Option Hit
  | 0, _, _, out => (out.reverse,none)
  | _+1, [], _, out => (out.reverse,none)
  | f+1, t :: ts, seen, out =>
    if seen.contains t.pc then step p i l r f ts seen out else
    let seen := seen.insert t.pc
    match p.code[t.pc]?.getD .done with
    | .done => (out.reverse,some ⟨t.start,i,t.slots⟩)
    | .read test n => step p i l r f ts seen (if r.any test then {t with pc := n} :: out else out)
    | .check test n => step p i l r f (if test l r then {t with pc := n} :: ts else ts) seen out
    | .fork a b => step p i l r f ({t with pc := a} :: {t with pc := b} :: ts) seen out
    | .mark k n => step p i l r f ({t with pc := n, slots := t.slots.setIfInBounds k (some i)} :: ts) seen out

def search (p : Prog) (cs : Array Char) (fromPos : Nat) : Option Hit := Id.run do
  let mut next := []
  let mut best := none
  for i in [fromPos:cs.size+1] do
    let ts := if best.isSome then next else next ++ [⟨p.entry,i,p.slots⟩]
    let prev := if i == 0 then none else cs[i-1]?
    let (more, found) := step p i prev cs[i]? (ts.length + 2*p.code.size + 1) ts {} []
    if found.isSome then best := found
    if more.isEmpty && best.isSome then return best
    next := more
  return best

def sectionOf (cs : Array Char) (lo hi : Nat) := String.ofList ((cs.extract lo hi).toList)

def captured (cs : Array Char) (h : Hit) (name : String) : String := Id.run do
  let some k := name.toNat? | return ""
  if name != toString k then return ""
  if k == 0 then return sectionOf cs h.lo h.hi
  let some lo := h.slots[2*k]?.join | return ""
  let some hi := h.slots[2*k+1]?.join | return ""
  return sectionOf cs lo hi

def expand (cs : Array Char) (h : Hit) : Nat → List Char → String → String
  | _, [], out => out
  | 0, _, out => out
  | f+1, '$' :: '$' :: ts, out => expand cs h f ts (out.push '$')
  | f+1, '$' :: ts, out => Id.run do
    let braces := ts.head? == some '{'
    let (id,rest) := (if braces then ts.drop 1 else ts).span CssPattern.word
    if id.isEmpty || (braces && rest.head? != some '}') then
      return expand cs h f ts (out.push '$')
    return expand cs h f (if braces then rest.drop 1 else rest) (out ++ captured cs h (.ofList id))
  | f+1, c :: ts, out => expand cs h f ts (out.push c)

def replaceAll (p : Prog) (input replacement : String) : String := Id.run do
  let cs := input.toList.toArray
  let tpl := replacement.toList
  let f := tpl.length
  let mut pos := 0
  let mut last := 0
  let mut prevEnd := none
  let mut out := ""
  for _ in [:cs.size+1] do
    let some h := search p cs pos | break
    if h.hi != h.lo || prevEnd != some h.lo then
      out := expand cs h f tpl (out ++ sectionOf cs last h.lo)
      last := h.hi
    prevEnd := some h.hi
    pos := if h.lo == h.hi then h.hi+1 else h.hi
    if pos > cs.size then break
  return out ++ sectionOf cs last cs.size

end Xq.XRegex
