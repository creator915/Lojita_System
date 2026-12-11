import Md.Types
namespace Md.SelectorModel
open Md.Types

/-- The left siblings are nearest first; the right siblings retain document order. -/
structure Frame where
  n : Node
  left : List Node
  right : List Node
  -- When coming up from a child, only materialize its updated DOM if a
  -- subtree-sensitive selector actually asks for the parent's contents.
  assembled : Option (Unit → Node) := none
  deriving Inhabited

def Frame.tree (f : Frame) : Node :=
  match f.assembled with | some buildIt => buildIt () | none => f.n

structure Cursor where
  f : Frame
  above : List Frame
  document : Bool
  deriving Inhabited

abbrev Pred := Cursor → Bool

def isEl : Node → Bool
  | .el t _ _ => !t.isEmpty
  | .txt _ => false

def white (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n' || c.toNat == 12

def wsUnicode (c : Char) : Bool :=
  white c || c.toNat == 11 || c.toNat == 133 || c.toNat == 160 ||
  c.toNat == 5760 || (8192 <= c.toNat && c.toNat <= 8202) ||
  [8232,8233,8239,8287,12288].contains c.toNat

/-- Common single-rune case mappings outside Basic Latin (upper range,
    lower-minus-upper, and stride). Unicode case folding is not expansion:
    a sharp S does not equal a pair of ASCII S's in an attribute selector. -/
def caseRuns : List (Nat × Nat × Nat × Nat) :=
  [(0xc0,0xd6,32,1), (0xd8,0xde,32,1), (0x100,0x12e,1,2),
   (0x132,0x136,1,2), (0x139,0x147,1,2), (0x14a,0x176,1,2), (0x179,0x17d,1,2),
   (0x1a0,0x1a4,1,2), (0x1cd,0x1db,1,2), (0x1de,0x1ee,1,2), (0x1f8,0x21e,1,2),
   (0x222,0x232,1,2), (0x246,0x24e,1,2), (0x370,0x372,1,2),
   (0x388,0x38a,37,1), (0x38e,0x38f,63,1), (0x391,0x3a1,32,1), (0x3a3,0x3ab,32,1),
   (0x3d8,0x3ee,1,2), (0x400,0x40f,80,1), (0x410,0x42f,32,1),
   (0x460,0x480,1,2), (0x48a,0x4be,1,2), (0x4c1,0x4cd,1,2), (0x4d0,0x52e,1,2),
   (0x531,0x556,48,1), (0x10a0,0x10c5,0x1c60,1), (0x13a0,0x13ef,0x97d0,1),
   (0x1e00,0x1e94,1,2), (0x1ea0,0x1efe,1,2), (0x2160,0x216f,16,1),
   (0x24b6,0x24cf,26,1), (0x2c00,0x2c2f,48,1), (0x2c80,0x2ce2,1,2),
   (0xff21,0xff3a,32,1), (0x10400,0x10427,40,1), (0x104b0,0x104d3,40,1),
   (0x10c80,0x10cb2,64,1), (0x118a0,0x118bf,32,1), (0x16e40,0x16e5f,32,1),
   (0x1e900,0x1e921,34,1)]

def casePairs : List (Nat × Nat) :=
  [(0x130,0x69),(0x178,0xff),(0x186,0x254),(0x18e,0x1dd),(0x18f,0x259),
   (0x197,0x268),(0x1b1,0x28a),(0x1b2,0x28b),(0x386,0x3ac),(0x38c,0x3cc),
   (0x3cf,0x3d7),(0x3f4,0x3b8),(0x3f9,0x3f2),(0x4c0,0x4cf),
   (0x1e9e,0xdf),(0x2126,0x3c9),(0x212a,0x6b),(0x212b,0xe5)]

def mapRune (up : Bool) (c : Char) : Char := Id.run do
  let n := c.toNat
  if n < 128 then return (if up then c.toUpper else c.toLower)
  if up then
    match n with
    | 0x3c2 => return Char.ofNat 0x3a3 | 0x17f => return 'S'
    | 0xb5 => return Char.ofNat 0x39c | 0x131 => return 'I'
    | _ => pure ()
  if n >= 0x1c90 && n <= 0x1cbf && !up then return Char.ofNat (n-0xbc0)
  if n >= 0x10d0 && n <= 0x10ff && up then return Char.ofNat (n+0xbc0)
  for (lo,hi,d,s) in caseRuns do
    let x := if up then n-d else n
    if lo <= x && x <= hi && (x-lo)%s == 0 then return Char.ofNat (if up then x else x+d)
  for (a,b) in casePairs do
    if up && n == b then return Char.ofNat a
    if !up && n == a then return Char.ofNat b
  return c

def foldRune (c : Char) : Char :=
  match c.toNat with
  | 0x130 | 0x131 => c | 0x17f => 's'
  | 0x3c2 => Char.ofNat 0x3c3 | 0xb5 => Char.ofNat 0x3bc
  | 0x3d0 => Char.ofNat 0x3b2 | 0x3d1 => Char.ofNat 0x3b8
  | 0x3d5 => Char.ofNat 0x3c6 | 0x3d6 => Char.ofNat 0x3c0
  | 0x3f0 => Char.ofNat 0x3ba | 0x3f1 => Char.ofNat 0x3c1 | 0x3f5 => Char.ofNat 0x3b5
  | _ => mapRune false c

def lowerText (s : String) : String := s.map (mapRune false)

def hasWord (s word : String) : Bool :=
  if !word.isEmpty then (s.splitToList white).contains word
  else
    let cs := s.toList
    cs.head?.any white || (cs.zip (cs.drop 1)).any fun (a,b) => white a && white b

def docFrame (ns : List Node) : Frame := ⟨.el "" [] ns,[],[],none⟩

def recursiveText (n : Node) : String :=
  match n with
  | .el "" _ _ => ""
  | _ => plainText n

def element : Pred := fun c => isEl c.f.n
def tag (t : String) : Pred := fun c => isEl c.f.n && c.f.n.tag == lowerText t

def attrTest (op key value : String) (fold : Bool) : Pred := fun c =>
  let fullFold := ["=","!=","~=","|="].contains op
  let norm := fun (s : String) => if !fold then s else if fullFold then s.map foldRune else lowerText s
  let v := norm value
  let check := fun (raw : String) =>
    let x := norm raw
    match op with
    | "=" | "!=" => x == v
    | "~=" => hasWord x v
    | "|=" => x == v || x.startsWith (v ++ "-")
    | "^=" => !(x.toList.all wsUnicode) && x.startsWith v
    | "$=" => !(x.toList.all wsUnicode) && x.endsWith v
    | "*=" => !(x.toList.all wsUnicode) && x.contains v
    | _ => true
  isEl c.f.n && ((c.f.n.attrs.any fun kv => kv.1 == key && check kv.2) != (op == "!="))

def ownText (n : Node) : String :=
  String.join (n.kids.filterMap fun | .txt s => some s | _ => none)

def empty : Pred := fun c =>
  isEl c.f.n && c.f.tree.kids.all (fun | .txt s => s.toList.all wsUnicode | .el .. => false)

def nthPos (ofType fromEnd : Bool) (a b : Int) : Pred := fun c =>
  let sibs := if fromEnd then c.f.right else c.f.left
  let pos : Int := Int.ofNat (1 + (sibs.countP fun n => isEl n && (!ofType || n.tag == c.f.n.tag)))
  isEl c.f.n && (if a == 0 then b == pos else (pos-b)%a == 0 && (pos-b)/a >= 0)

def onlyPos (ofType : Bool) : Pred := fun c =>
  let ok := fun n => isEl n && (!ofType || n.tag == c.f.n.tag)
  isEl c.f.n && !(c.f.left.any ok || c.f.right.any ok)

def hasLanguage (want : String) (ns : List Node) : Bool :=
  match ns with
  | [] => false
  | n :: rest =>
    match attr? n.attrs "lang" with
    | none => hasLanguage want rest
    | some lang => lang == want || lang.startsWith (want ++ "-") || hasLanguage want rest

def linkNode (n : Node) : Bool :=
  ["a","area","link"].contains n.tag && (attr? n.attrs "href").isSome

def isInput (n : Node) : Bool := ["input","button","select","textarea"].contains n.tag

def fieldsetDisables (f : Frame) (above : List Frame) : Bool :=
  match above with
  | [] => false
  | par :: rest =>
    let exc := f.n.tag == "legend" && !(f.left.any fun n => n.tag == "legend")
    (par.n.tag == "fieldset" && (attr? par.n.attrs "disabled").isSome && !exc) ||
      fieldsetDisables par rest

def disableCap (n : Node) : Bool :=
  isInput n || ["fieldset","optgroup","option","menuitem"].contains n.tag

def disabled : Pred := fun c =>
  disableCap c.f.n && ((attr? c.f.n.attrs "disabled").isSome ||
    ((isInput c.f.n || c.f.n.tag == "option") && fieldsetDisables c.f c.above))

def enabled : Pred := fun c => linkNode c.f.n || (disableCap c.f.n && !disabled c)
def checked : Pred := fun c =>
  let n := c.f.n
  (n.tag == "option" && (attr? n.attrs "selected").isSome) ||
  (["input","menuitem"].contains n.tag && ["radio","checkbox"].contains (attr n.attrs "type").toLower &&
    (attr? n.attrs "checked").isSome)

mutual
  def anyBelowNode (p : Pred) (childOnly d : Bool) (n : Node) (l r : List Node)
      (above : List Frame) : Bool :=
    let f : Frame := ⟨n,l,r,none⟩
    p ⟨f,above,d⟩ || (!childOnly && match n with
      | .txt _ => false
      | .el _ _ ns => anyBelowList p childOnly d ns [] (f :: above))
  termination_by sizeOf n
  def anyBelowList (p : Pred) (childOnly d : Bool) (ns l : List Node)
      (above : List Frame) : Bool :=
    match ns with
    | [] => false
    | n :: r => anyBelowNode p childOnly d n l r above ||
      anyBelowList p childOnly d r (n :: l) above
  termination_by sizeOf ns
end

def has (childOnly : Bool) (p : Pred) : Pred := fun c =>
  element c && anyBelowList p childOnly c.document c.f.tree.kids [] (c.f :: c.above)

def preceding (p : Pred) (adj d : Bool) (above : List Frame) (left right : List Node) : Bool :=
  match left with
  | [] => false
  | n :: rest =>
    if adj && isEl n then p ⟨⟨n, rest, right,none⟩, above, d⟩
    else ((!adj && p ⟨⟨n, rest, right,none⟩, above, d⟩) || preceding p adj d above rest (n :: right))

def ancestor (p : Pred) (direct d : Bool) (f : Frame) (above : List Frame) : Bool :=
  match above with
  | [] => false
  | parent :: rest =>
    let par : Frame := {parent with assembled := some fun _ =>
      match parent.n with
      | .el t a _ => .el t a (f.left.reverseAux (f.tree :: f.right))
      | n => n }
    p ⟨par,rest,d⟩ || (!direct && ancestor p direct d par rest)

def combine (op : Char) (lhs rhs : Pred) : Pred := fun c =>
  rhs c && match op with
    | '+' | '~' => preceding lhs (op == '+') c.document c.above c.f.left (c.f.tree :: c.f.right)
    | _ => ancestor lhs (op == '>') c.document c.f c.above

end Md.SelectorModel
