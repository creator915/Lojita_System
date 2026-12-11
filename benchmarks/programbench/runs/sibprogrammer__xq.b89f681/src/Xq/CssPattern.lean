import Std.Data.HashSet.Basic
namespace Xq.CssPattern

abbrev Positions := Std.HashSet Nat
abbrev Program := Array Char → Positions → Positions
abbrev ClassFn := Char → Bool

def eps : Program := fun _ p => p
def cat (a b : Program) : Program := fun cs p => b cs (a cs p)
def alt (a b : Program) : Program := fun cs p => (a cs p).union (b cs p)

def letter (ok : ClassFn) : Program := fun cs p =>
  p.fold (fun acc i => if cs[i]?.any ok then acc.insert (i+1) else acc) ({} : Positions)

def assertion (ok : Option Char → Option Char → Bool) : Program := fun cs p =>
  p.fold (fun acc i => if ok (if i == 0 then none else cs[i-1]?) cs[i]? then acc.insert i else acc)
    ({} : Positions)

def times (f : Positions → Positions) : Nat → Positions → Positions
  | 0, p => p
  | n+1, p =>
    if p.isEmpty then p else
      let q := f p
      if q.size == p.size && p.fold (fun ok i => ok && q.contains i) true then q else times f n q

def extend (f : Positions → Positions) : Nat → Positions → Positions
  | 0, p => p
  | n+1, p =>
    let q := p.union (f p)
    if q.size == p.size then p else extend f n q

-- Keep only reachable input offsets. A closure stabilizes after at most one
-- fresh offset per iteration; nullable inner patterns cannot loop forever.
def rep (f : Program) (lo : Nat) (hi : Option Nat) : Program := fun cs p =>
  let required := times (f cs) lo p
  let extra := min (cs.size+1) ((hi.map (· - lo)).getD (cs.size+1))
  extend (f cs) extra required

structure Flags where
  icase : Bool := false
  lines : Bool := false
  dotAll : Bool := false

structure Group where
  flags : Flags := {}
  choices : Option Program := none
  chain : Program := eps
  atom : Option Program := none
  repeated : Bool := false

def commit (g : Group) := g.atom.elim g.chain (cat g.chain)
def finish (g : Group) := g.choices.elim (commit g) (fun pre => alt pre (commit g))
def push (g : Group) (atom : Program) : Group :=
  {g with chain := commit g, atom := some atom, repeated := false}

def word (c : Char) := c.isAlphanum || c == '_'
def blanks (c : Char) := c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '\x0c'
def eqChar (flags : Flags) (v c : Char) := c == v || (flags.icase && c.toLower == v.toLower)

inductive UnitItem where | lit (c : Char) | cls (f : ClassFn)

def unitTest (flags : Flags) : UnitItem → ClassFn
  | .lit v => eqChar flags v
  | .cls f => f

def escape : Char → Option UnitItem
  | 'd' => some (.cls Char.isDigit)
  | 'D' => some (.cls fun c => !c.isDigit)
  | 'w' => some (.cls word)
  | 'W' => some (.cls fun c => !word c)
  | 's' => some (.cls blanks)
  | 'S' => some (.cls fun c => !blanks c)
  | 'n' => some (.lit '\n')
  | 'r' => some (.lit '\r')
  | 't' => some (.lit '\t')
  | 'f' => some (.lit '\x0c')
  | 'v' => some (.lit '\x0b')
  | 'a' => some (.lit '\x07')
  | c => if c.isAlphanum then none else some (.lit c)

def unitFrom : List Char → Option (UnitItem × List Char)
  | '\\' :: c :: cs => (escape c).map fun u => (u,cs)
  | c :: cs => some (.lit c,cs)
  | [] => none

def classParts (flags : Flags) : Nat → List Char → List ClassFn → Option (ClassFn × List Char)
  | 0, _, _ => none
  | k+1, cs, tests => do
    if let ']' :: rest := cs then
      if !tests.isEmpty then return (fun c => tests.any (· c),rest)
    let (u,rs) ← unitFrom cs
    if let '-' :: d :: tail := rs then
      if d != ']' then
        let (v,tail') ← unitFrom (d :: tail)
        let .lit a := u | none
        let .lit b := v | none
        if a > b then none else
          let inside := fun c => a <= c && c <= b
          let test := fun (c : Char) => inside c ||
            (flags.icase && (inside c.toLower || inside c.toUpper))
          return ← classParts flags k tail' (test :: tests)
    classParts flags k rs (unitTest flags u :: tests)

def interval (cs : List Char) : Option ((Nat × Option Nat) × List Char) := do
  let (ds,rs) := cs.span Char.isDigit
  let lo ← (String.ofList ds).toNat?
  match rs with
  | '}' :: tail => return ((lo,some lo),tail)
  | ',' :: rest =>
    let (ns,rs') := rest.span Char.isDigit
    let '}' :: tail := rs' | none
    if ns.isEmpty then return ((lo,none),tail)
    return ((lo,some (← (String.ofList ns).toNat?)),tail)
  | _ => none

def quantify (g : Group) (lo : Nat) (hi : Option Nat) : Option Group := do
  let f ← g.atom
  if g.repeated || lo > 1000 || hi.any (fun n => n < lo || n > 1000) then none else
    return {g with atom := some (rep f lo hi), repeated := true}

def lazyTail : List Char → List Char | '?' :: cs => cs | cs => cs

def settings (flags : Flags) (cs : List Char) : Option (Flags × Bool × List Char) := do
  let (opts,rs) := cs.span (fun c => ['i','m','s','U','-'].contains c)
  let (f,_) := opts.foldl (fun (f,on) c =>
    if c == '-' then (f,false) else
      (if c == 'i' then {f with icase := on} else if c == 's' then {f with dotAll := on}
       else if c == 'm' then {f with lines := on} else f,on)) (flags,true)
  match rs with
  | ':' :: tail => return (f,true,tail)
  | ')' :: tail => if opts.isEmpty then none else some (f,false,tail)
  | _ => none

def parseLoop : Nat → List Char → Group → List Group → Option Program
  | 0, _, _, _ => none
  | _+1, [], g, gs => if gs.isEmpty then some (finish g) else none
  | k+1, c :: cs, g, gs => do
    match c with
    | '(' =>
      if let '?' :: tail := cs then
        let (f,grouped,rest) ← settings g.flags tail
        if grouped then parseLoop k rest {flags := f} (g :: gs) else parseLoop k rest {g with flags := f} gs
      else parseLoop k cs {flags := g.flags} (g :: gs)
    | ')' =>
      let outer :: more := gs | none
      parseLoop k cs (push outer (finish g)) more
    | '|' => parseLoop k cs {flags := g.flags, choices := some (finish g)} gs
    | '*' => parseLoop k (lazyTail cs) (← quantify g 0 none) gs
    | '+' => parseLoop k (lazyTail cs) (← quantify g 1 none) gs
    | '?' => parseLoop k (lazyTail cs) (← quantify g 0 (some 1)) gs
    | '{' =>
      if let some ((lo,hi),rs) := interval cs then
        parseLoop k (lazyTail rs) (← quantify g lo hi) gs
      else parseLoop k cs (push g (letter (eqChar g.flags c))) gs
    | '[' =>
      let neg := cs.head? == some '^'
      let (p,rs) ← classParts g.flags (k+1) (if neg then cs.drop 1 else cs) []
      parseLoop k rs (push g (letter (fun ch => p ch != neg))) gs
    | '.' => parseLoop k cs (push g (letter fun ch => ch != '\n' || g.flags.dotAll)) gs
    | '^' => parseLoop k cs (push g (assertion fun l _ => l.isNone || (g.flags.lines && l == some '\n'))) gs
    | '$' => parseLoop k cs (push g (assertion fun _ r => r.isNone || (g.flags.lines && r == some '\n'))) gs
    | '\\' =>
      let d :: rest := cs | none
      let f ← match d with
        | 'b' | 'B' => some (assertion (fun l r => (l.any word != r.any word) == (d == 'b')))
        | 'A' => some (assertion (fun l _ => l.isNone))
        | 'z' => some (assertion (fun _ r => r.isNone))
        | _ => (escape d).map fun u => letter (unitTest g.flags u)
      parseLoop k rest (push g f) gs
    | _ => parseLoop k cs (push g (letter (eqChar g.flags c))) gs

def compile (pattern : String) : Option (String → Bool) := do
  let f ← parseLoop (pattern.length+1) pattern.toList {} []
  return fun s =>
    let cs := s.toList.toArray
    let starts := (List.range (cs.size+1)).foldl (fun p i => p.insert i) ({} : Positions)
    !(f cs starts).isEmpty

end Xq.CssPattern
