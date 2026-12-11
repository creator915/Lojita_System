import JsV.Types
import JsV.Unicode
namespace JsV.RegexSyntax

def dec (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def letter (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def word (c : Char) : Bool := letter c || dec c || c == '_'
def hex (c : Char) : Bool := dec c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
def value16 (c : Char) : Nat :=
  if dec c then c.toNat - 48 else c.toLower.toNat - 97 + 10
def number (cs : List Char) : Nat := cs.foldl (fun v c => v*10 + (c.toNat-48)) 0
def fromHex (cs : List Char) : Nat := cs.foldl (fun v c => v*16 + value16 c) 0

inductive Category where
  | digit | wordChar | space | property (name : String)
  deriving Inhabited

inductive Piece where
  | span (lo hi : Nat)
  | cat (kind : Category) (positive : Bool)
  deriving Inhabited

inductive Assertion where
  | beginText | endText | wordEdge (positive : Bool)
  deriving Inhabited

inductive Rx where
  | empty
  | cls (positive : Bool) (pieces : List Piece)
  | dot
  | check (test : Assertion)
  | seq (a b : Rx)
  | alt (a b : Rx)
  | rep (a : Rx) (lo : Nat) (hi : Option Nat) (lazyOrder : Bool)
  | group (n : Nat) (a : Rx)
  | look (behind positive : Bool) (a : Rx)
  | refNum (n : Nat)
  | mods (flags : String) (a : Rx)
  | refName (name : String)
  deriving Inhabited

def literal (n : Nat) : Piece := .span n n

def fixedHex (n : Nat) (cs : List Char) : Option (Nat × List Char) :=
  let ds := cs.take n
  if ds.length == n && ds.all hex then some (fromHex ds, cs.drop n) else none

def readU : List Char → Option (Nat × List Char)
  | '{' :: cs =>
    let ds := cs.takeWhile hex
    match cs.dropWhile hex with
    | '}' :: more =>
      let v := fromHex ds
      if ds.isEmpty || v > 0x10ffff then none else some (v, more)
    | _ => none
  | cs => do
    let (v, more) ← fixedHex 4 cs
    if 0xd800 ≤ v && v ≤ 0xdbff then
      if let '\\' :: 'u' :: t := more then
        if let some (w, tail) := fixedHex 4 t then
          if 0xdc00 ≤ w && w ≤ 0xdfff then
            return (0x10000 + (v-0xd800)*1024 + (w-0xdc00), tail)
    return (v, more)

def supportedProperty (s : String) : Bool :=
  ["Any", "ASCII", "ASCII_Hex_Digit", "AHex", "White_Space", "space", "Join_Control",
   "Noncharacter_Code_Point", "Decimal_Number", "Nd", "digit", "Regional_Indicator",
   "gc=Nd", "gc=Decimal_Number", "General_Category=Decimal_Number", "General_Category=Nd"].contains s || JsV.Unicode.acceptsName s

def readPiece (inClass : Bool) : List Char → Option (Piece × List Char)
  | [] => none
  | c :: cs =>
    let unit := fun (n : Nat) => some (literal n, cs)
    let cat := fun (k : Category) => some (Piece.cat k (c == c.toLower), cs)
    match c with
    | 'd' | 'D' => cat .digit
    | 'w' | 'W' => cat .wordChar
    | 's' | 'S' => cat .space
    | 't' => unit 9
    | 'n' => unit 10
    | 'v' => unit 11
    | 'f' => unit 12
    | 'r' => unit 13
    | 'b' => none
    | '0' => if cs.head?.any dec then none else unit 0
    | 'x' => (fixedHex 2 cs).map fun (v, t) => (literal v, t)
    | 'u' => (readU cs).map fun (v, t) => (literal v, t)
    | 'c' => match cs with
      | d :: t => if letter d then some (literal (d.toNat % 32), t) else none
      | [] => none
    | 'p' | 'P' => do
      let '{' :: t := cs | none
      let '}' :: rest := t.dropWhile (· != '}') | none
      let name := String.ofList (t.takeWhile (· != '}'))
      if supportedProperty name then some (.cat (.property name) (c == 'p'), rest) else none
    | _ =>
      if "^$\\.*+?()[]{}|/".toList.contains c || (inClass && c == '-') then unit c.toNat else none

inductive ClassTok where
  | val (p : Piece)
  | dash

def ClassTok.piece : ClassTok → Piece
  | .val p => p
  | .dash => literal 45

def readClassAux : Nat → List Char → List ClassTok → Option (List ClassTok × List Char)
  | _+1, ']' :: t, acc => some (acc.reverse, t)
  | n+1, '\\' :: t, acc => do
    let (v, more) ← readPiece true t
    readClassAux n more (.val v :: acc)
  | n+1, '-' :: t, acc => readClassAux n t (.dash :: acc)
  | n+1, c :: t, acc => readClassAux n t (.val (literal c.toNat) :: acc)
  | _, _, _ => none

def ranges : List ClassTok → Option (List Piece)
  | a :: .dash :: b :: t => do
    let .span lo _ := a.piece | none
    let .span hi _ := b.piece | none
    if lo ≤ hi then return .span lo hi :: (← ranges t) else none
  | a :: t => (ranges t).map (a.piece :: ·)
  | [] => some []

def readClass (cs : List Char) : Option (Rx × List Char) := do
  let (pos, tail) := match cs with
    | '^' :: t => (false,t)
    | _ => (true,cs)
  let (xs, t) ← readClassAux (tail.length+1) tail []
  guard (!xs.isEmpty)
  return (.cls pos (← ranges xs), t)

inductive Wrap where
  | plain | cap (index : Nat) | look (behind positive : Bool) | mods (s : String)
  deriving Inhabited

structure Frame where
  revSeq : List Rx := []
  revAlt : List Rx := []
  repeatOK : Bool := false
  modes : String := ""
  deriving Inhabited

def Frame.add (f : Frame) (r : Rx) (q : Bool := true) : Frame :=
  { f with revSeq := r :: f.revSeq, repeatOK := q }

def Frame.concatSeq (f : Frame) : Rx :=
  match f.revSeq with
  | [] => .empty
  | a :: t => t.foldl (fun acc b => .seq b acc) a

def Frame.branch (f : Frame) : Frame := { modes := f.modes, revAlt := f.concatSeq :: f.revAlt }
def Frame.finish (f : Frame) : Rx := f.revAlt.foldl (fun acc b => .alt b acc) f.concatSeq

def nameStart (c : Char) := letter c || c == '_' || c == '$' || c.toNat ≥ 128
def readName (cs : List Char) : Option (String × List Char) := do
  let ds := cs.takeWhile (fun c => nameStart c || dec c)
  let d :: _ := ds | none
  let '>' :: t := cs.drop ds.length | none
  if nameStart d then some (String.ofList ds,t) else none

structure ParseState where
  frame : Frame := {}
  stack : List (Wrap × Frame) := []
  count : Nat := 0
  names : List (String × Nat) := []
  numsUsed : List Nat := []
  namesUsed : List String := []
  deriving Inhabited

def ParseState.add (s : ParseState) (r : Rx) (q : Bool := true) : ParseState :=
  {s with frame := s.frame.add r q}
def ParseState.push (s : ParseState) (w : Wrap) : ParseState :=
  {s with frame := {}, stack := (w,s.frame) :: s.stack}

def openGroup (s : ParseState) : List Char → Option (ParseState × List Char)
  | '?' :: ':' :: t => some (s.push .plain, t)
  | '?' :: '=' :: t => some (s.push (.look false true), t)
  | '?' :: '!' :: t => some (s.push (.look false false), t)
  | '?' :: '<' :: '=' :: t => some (s.push (.look true true), t)
  | '?' :: '<' :: '!' :: t => some (s.push (.look true false), t)
  | '?' :: '<' :: t => do
    let (name, more) ← readName t
    if (s.names.lookup name).isSome then none else
      let i := s.count+1
      return (({s with count := i, names := (name,i) :: s.names}).push (.cap i), more)
  | '?' :: cs => do
    let flags := cs.takeWhile (fun c => "ims-".toList.contains c)
    if flags.isEmpty then none else
      match cs.drop flags.length with
      | ':' :: rest => some (s.push (.mods (String.ofList flags)), rest)
      | ')' :: rest => some ({s with frame := {s.frame with modes := s.frame.modes ++ String.ofList flags}}, rest)
      | _ => none
  | t => some (({s with count := s.count+1}).push (.cap (s.count+1)), t)

def closeGroup (s : ParseState) : Option ParseState := do
  let (w,f) :: stack := s.stack | none
  let r := s.frame.finish
  let f' := match w with
    | .plain => f.add r
    | .cap n => f.add (.group n r)
    | .mods flags => f.add (.mods flags r)
    | .look b p => f.add (.look b p r) false
  return {s with frame := f', stack := stack}

def braces (cs : List Char) : Option ((Nat × Option Nat) × List Char) := do
  let ds := cs.takeWhile dec
  if ds.isEmpty then none else
    let lo := number ds
    match cs.dropWhile dec with
    | '}' :: t => some ((lo, some lo), t)
    | ',' :: '}' :: t => some ((lo, none), t)
    | ',' :: t =>
      let es := t.takeWhile dec
      let '}' :: more := t.dropWhile dec | none
      let hi := number es
      if !es.isEmpty && lo ≤ hi then some ((lo, some hi), more) else none
    | _ => none

def repeatLast (s : ParseState) (lo : Nat) (hi : Option Nat) (cs : List Char) :
    Option (ParseState × List Char) := do
  if !s.frame.repeatOK then none else
    let a :: rest := s.frame.revSeq | none
    let (lazyOrder,t) := match cs with
      | '?' :: more => (true, more)
      | _ => (false, cs)
    return ({s with frame := {s.frame with revSeq := .rep a lo hi lazyOrder :: rest, repeatOK := false}}, t)

structure Parsed where
  root : Rx
  names : List (String × Nat)
  hasRef : Bool

def scan : Nat → List Char → ParseState → Option Parsed
  | _, [], s =>
    if s.stack.isEmpty && s.numsUsed.all (· ≤ s.count) &&
        s.namesUsed.all (fun nm => (s.names.lookup nm).isSome) then
      some ⟨s.frame.finish,s.names,!s.numsUsed.isEmpty || !s.namesUsed.isEmpty⟩
    else none
  | 0, _ :: _, _ => none
  | n+1, c :: t, s => do
    match c with
    | '(' => let (s',more) ← openGroup s t; scan n more s'
    | ')' => scan n t (← closeGroup s)
    | '|' => scan n t {s with frame := s.frame.branch}
    | '^' => scan n t (s.add (.check .beginText) false)
    | '$' => scan n t (s.add (.check .endText) false)
    | '.' => scan n t (s.add .dot)
    | '[' => let (r,more) ← readClass t; scan n more (s.add r)
    | ']' | '}' => none
    | '*' | '+' | '?' | '{' =>
      let ((lo,hi),more) ← match c with
        | '*' => some ((0,none),t)
        | '+' => some ((1,none),t)
        | '?' => some ((0,some 1),t)
        | _ => braces t
      let (s', rest) ← repeatLast s lo hi more
      scan n rest s'
    | '\\' =>
      match t with
      | 'b' :: more => scan n more (s.add (.check (.wordEdge true)) false)
      | 'B' :: more => scan n more (s.add (.check (.wordEdge false)) false)
      | 'k' :: '<' :: more =>
        let (name, rest) ← readName more
        scan n rest (({s with namesUsed := name :: s.namesUsed}).add (.refName name))
      | d :: _ =>
        if dec d && d != '0' then
          let i := number (t.takeWhile dec)
          scan n (t.dropWhile dec) (({s with numsUsed := i :: s.numsUsed}).add (.refNum i))
        else
          let (p,more) ← readPiece false t
          scan n more (s.add (.cls true [p]))
      | [] => none
    | _ => scan n t (s.add (.cls true [literal c.toNat]))

def parse (pat : String) : Option Parsed :=
  let cs := pat.toList
  scan cs.length cs {}

end JsV.RegexSyntax
