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
  | neg (x : Piece)
  | set (op : Char) (x y : Piece)
  | cat (kind : Category) (positive : Bool)
  deriving Inhabited

inductive Assertion where
  | absoluteStart | absoluteEnd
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
  | atomic (a : Rx)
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
      if ds.isEmpty || v > 0x10ffff || (0xd800 ≤ v && v ≤ 0xdfff) then none else some (v, more)
    | _ => none
  | cs => do
    let (v, more) ← fixedHex 4 cs
    guard (v < 0xd800 || v > 0xdfff)
    return (v, more)

def supportedProperty (s : String) : Bool :=
  ["Alphabetic","Lowercase","Uppercase","Emoji","Emoji_Presentation","Extended_Pictographic",
   "XID_Start","XID_Continue","ID_Start","ID_Continue","Any", "ASCII", "ASCII_Hex_Digit", "AHex", "White_Space", "space", "Join_Control",
   "Noncharacter_Code_Point", "Decimal_Number", "Nd", "digit", "Regional_Indicator",
   "gc=Nd", "gc=Decimal_Number", "General_Category=Decimal_Number", "General_Category=Nd"].contains s || JsV.Unicode.acceptsName s

def readPiece (syntaxOnly : Bool) : List Char → Option (Piece × List Char)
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
    | '0' => if syntaxOnly then unit 0 else none
    | 'x' => ((if cs.head? == some '{' then readU cs else fixedHex 2 cs)).map fun (v, t) => (literal v, t)
    | 'u' => (readU cs).map fun (v, t) => (literal v, t)
    | 'c' => match cs with
      | d :: t => if letter d then some (literal (d.toNat % 32), t) else none
      | [] => none
    | 'p' | 'P' => do
      let (name,rest) ← match cs with
        | '{' :: t => do
          let '}' :: rest := t.dropWhile (· != '}') | none
          pure (String.ofList (t.takeWhile (· != '}')), rest)
        | a::t => pure (String.singleton a, t)
        | [] => none
      guard (!name.isEmpty && (syntaxOnly || supportedProperty name))
      return (.cat (.property name) (c == 'p'), rest)
    | _ => if !letter c && !dec c then unit c.toNat else none

inductive ClassTok where
  | val (p : Piece)
  | dash

def ClassTok.piece : ClassTok → Piece
  | .val p => p
  | .dash => literal 45

def ranges : List ClassTok → Option (List Piece)
  | a :: .dash :: b :: t => do
    let .span lo _ := a.piece | none
    let .span hi _ := b.piece | none
    if lo ≤ hi then return .span lo hi :: (← ranges t) else none
  | a :: t => (ranges t).map (a.piece :: ·)
  | [] => some []

def unionPiece (acc : List ClassTok) : Option Piece := do
  let x::xs ← ranges acc.reverse | none
  return xs.foldl (.set '|') x

def closeSet (prev : Option (Piece × Char)) (acc : List ClassTok) : Option Piece := do
  let p ← unionPiece acc
  return match prev with | none => p | some (l,op) => .set op l p

def asciiClass (cs : List Char) : Option (Piece × List Char) := do
  let ':' :: t := cs | none
  let (pos,t) := if t.head? == some '^' then (false,t.drop 1) else (true,t)
  let ':' :: ']' :: tail := t.dropWhile letter | none
  let name := String.ofList (t.takeWhile letter)
  guard (["alnum","alpha","ascii","blank","cntrl","digit","graph","lower","print","punct","space","upper","word","xdigit"].contains name)
  return (.cat (.property ("posix:" ++ name)) pos,tail)

-- Within a character class, juxtaposition binds tighter than binary
-- set operations. A nested bracket expression yields one class operand.
def readClassAux (syn : Bool) : Nat → List Char → List ClassTok →
    Option (Piece × Char) → Option (Piece × List Char)
  | 0, _, _, _ => none
  | _, [], _, _ => none
  | n+1, c :: t, acc, prev => do
    if c == ']' && !acc.isEmpty then return (← closeSet prev acc,t)
    if c == '\\' then
      let (v, more) ← readPiece syn t
      return ← readClassAux syn n more (.val v :: acc) prev
    if c == '[' then
      let (p,rest) ← match asciiClass t with
        | some p => pure p
        | none => do
          let neg := t.head? == some '^'
          let (v, rest) ← readClassAux syn n (if neg then t.drop 1 else t) [] none
          pure (if neg then Piece.neg v else v,rest)
      return ← readClassAux syn n rest (.val p :: acc) prev
    if ['&','-','~'].contains c && t.head? == some c && !acc.isEmpty then
      let left ← closeSet prev acc
      return ← readClassAux syn n (t.drop 1) [] (some (left,c))
    let tkn := if c == '-' then ClassTok.dash else .val (literal c.toNat)
    readClassAux syn n t (tkn :: acc) prev

def readClass (syn : Bool) (cs : List Char) : Option (Rx × List Char) := do
  let (pos, tail) := match cs with
    | '^' :: t => (false,t)
    | _ => (true,cs)
  let (p, t) ← readClassAux syn (tail.length+1) tail [] none
  return (.cls pos [p], t)

inductive Wrap where
  | plain | cap (index : Nat) | look (behind positive : Bool) | mods (s : String)
  deriving Inhabited

structure Frame where
  revSeq : List Rx := []
  revAlt : List Rx := []
  repeatOK : Bool := false
  modes : String := ""
  freeSpace : Bool := false
  deriving Inhabited

def Frame.add (f : Frame) (r : Rx) (q : Bool := true) : Frame :=
  { f with revSeq := (if f.modes.isEmpty then r else .mods f.modes r) :: f.revSeq, repeatOK := q }

def Frame.concatSeq (f : Frame) : Rx :=
  match f.revSeq with
  | [] => .empty
  | a :: t => t.foldl (fun acc b => .seq b acc) a

def Frame.branch (f : Frame) : Frame := { modes := f.modes, freeSpace := f.freeSpace, revAlt := f.concatSeq :: f.revAlt }
def Frame.finish (f : Frame) : Rx := f.revAlt.foldl (fun acc b => .alt b acc) f.concatSeq

def nameStart (c : Char) := letter c || c == '_' || c == '$' || c.toNat ≥ 128
def readName (cs : List Char) : Option (String × List Char) := do
  let ds := cs.takeWhile (fun c => nameStart c || dec c)
  let d :: _ := ds | none
  let '>' :: t := cs.drop ds.length | none
  if nameStart d then some (String.ofList ds,t) else none

structure ParseState where
  syntaxOnly : Bool := false
  frame : Frame := {}
  stack : List (Wrap × Frame) := []
  count : Nat := 0
  names : List (String × Nat) := []
  numsUsed : List Nat := []
  namesUsed : List String := []
  deriving Inhabited

def ParseState.add (s : ParseState) (r : Rx) (q : Bool := true) : ParseState :=
  {s with frame := s.frame.add r q}
def freeMode (start : Bool) (flags : String) : Bool :=
  (flags.toList.foldl (fun (on, skip) c =>
    if c == '-' then (false, skip) else if c == 'x' then (on, on) else (on, skip)) (true, start)).2

def ParseState.push (s : ParseState) (w : Wrap) : ParseState :=
  let freeSpace := match w with
    | .mods ms => freeMode s.frame.freeSpace ms
    | _ => s.frame.freeSpace
  {s with frame := {freeSpace}, stack := (w,s.frame) :: s.stack}

def openGroup (s : ParseState) : List Char → Option (ParseState × List Char)
  | '?' :: ':' :: t => some (s.push .plain, t)
  | '?' :: '=' :: t => some (s.push (.look false true), t)
  | '?' :: '!' :: t => some (s.push (.look false false), t)
  | '?' :: '<' :: '=' :: t => some (s.push (.look true true), t)
  | '?' :: '<' :: '!' :: t => some (s.push (.look true false), t)
  | '?' :: '<' :: t | '?' :: 'P' :: '<' :: t => do
    let (name, more) ← readName t
    if (s.names.lookup name).isSome then none else
      let i := s.count+1
      return (({s with count := i, names := (name,i) :: s.names}).push (.cap i), more)
  | '?' :: cs => do
    let flags := cs.takeWhile (fun c => "imsxuU-".toList.contains c)
    if flags.isEmpty then none else
      match cs.drop flags.length with
      | ':' :: rest => some (s.push (.mods (String.ofList flags)), rest)
      | ')' :: rest =>
        let ms := String.ofList flags
        some ({s with frame := {s.frame with modes := s.frame.modes ++ ms, freeSpace := freeMode s.frame.freeSpace ms}}, rest)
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
  if !s.frame.repeatOK && !s.syntaxOnly then none else
    let limit := if s.syntaxOnly then 4294967295 else 300000
    guard (lo ≤ limit && hi.getD 0 ≤ limit)
    let a :: rest := s.frame.revSeq | none
    let (lazyOrder,t) := match cs with
      | '?' :: more => (true, more)
      | _ => (false, cs)
    let r := Rx.rep a lo hi lazyOrder
    let possessive := !lazyOrder && t.head? == some '+'
    let r := if possessive then Rx.atomic r else r
    return ({s with frame := {s.frame with revSeq := r :: rest, repeatOK := false}}, if possessive then t.drop 1 else t)

def backtracking : Rx → Bool
  | .group _ a | .mods _ a | .rep a _ _ _ => backtracking a
  | .alt a b | .seq a b => backtracking a || backtracking b
  | .look .. | .refNum .. | .refName .. | .atomic .. => true
  | _ => false

structure Parsed where
  root : Rx
  names : List (String × Nat)
  hasRef : Bool

def scan : Nat → List Char → ParseState → Option Parsed
  | _, [], s =>
    if s.stack.isEmpty && (s.syntaxOnly ||
        (s.numsUsed.all (· ≤ s.count) && (s.numsUsed.isEmpty || s.names.isEmpty))) then
      some ⟨s.frame.finish,s.names,!s.numsUsed.isEmpty || !s.namesUsed.isEmpty⟩
    else none
  | 0, _ :: _, _ => none
  | n+1, c :: t, s => do
    if s.frame.freeSpace && c.isWhitespace then return ← scan n t s
    if s.frame.freeSpace && c == '#' then return ← scan n (t.dropWhile (· != '\n')) s
    match c with
    | '(' => let (s',more) ← openGroup s t; scan n more s'
    | ')' => scan n t (← closeGroup s)
    | '|' => scan n t {s with frame := s.frame.branch}
    | '^' => scan n t (s.add (.check .beginText) false)
    | '$' => scan n t (s.add (.check .endText) false)
    | '.' => scan n t (s.add .dot)
    | '[' => let (r,more) ← readClass s.syntaxOnly t; scan n more (s.add r)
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
      | 'A' :: more => scan n more (s.add (.check .absoluteStart) false)
      | 'z' :: more => scan n more (s.add (.check .absoluteEnd) false)
      | d :: _ =>
        if dec d && d != '0' then
          let i := number (t.takeWhile dec)
          scan n (t.dropWhile dec) (({s with numsUsed := i :: s.numsUsed}).add (.refNum i))
        else
          let (p,more) ← readPiece s.syntaxOnly t
          scan n more (s.add (.cls true [p]))
      | [] => none
    | _ => scan n t (s.add (.cls true [literal c.toNat]))

def parse (pat : String) (syntaxOnly := false) : Option Parsed :=
  let cs := pat.toList
  scan cs.length cs {syntaxOnly}

end JsV.RegexSyntax
