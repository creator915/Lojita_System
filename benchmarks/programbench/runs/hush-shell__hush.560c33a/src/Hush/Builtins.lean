import Hush.Raw
import Hush.Types
import Hush.Ops
import Hush.Number
import Hush.Runtime
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.PosixFunctor
namespace Hush.Builtins
open Hush.Types Hush.Runtime LojitaCtx.Posix LojitaCtx.Oracle

-- Check arity before interpreting any of the arguments.
private def nullary (args : List Val) (p : Pos) (act : Unit → R Val) : R Val :=
  match args with
  | [] => act ()
  | _ => arityErr p args.length 0

private def unary (args : List Val) (p : Pos) (f : Val → R Val) : R Val :=
  match args with
  | [a] => f a
  | _ => arityErr p args.length 1

private def binary (args : List Val) (p : Pos) (f : Val → Val → R Val) : R Val :=
  match args with
  | [a, b'] => f a b'
  | _ => arityErr p args.length 2

private def ternary (args : List Val) (p : Pos) (f : Val → Val → Val → R Val) : R Val :=
  match args with
  | [a, b', c] => f a b' c
  | _ => arityErr p args.length 3

private def stringArg (p : Pos) : Val → R String
  | .str s => pure s
  | v => typeErr p v "string"

private def intArg (p : Pos) : Val → R Int
  | .int i => pure i
  | v => typeErr p v "int"

private def arrayArg (p : Pos) : Val → R Nat
  | .arr id => pure id
  | v => typeErr p v "array"

private def invalid {α : Type} (p : Pos) (v : Val) (expected : String) : R α := do
  failAt p ("invalid value (" ++ render (← get) v true ++ "), expected " ++ expected)

-- A successful write must consume a positive prefix. The finite FreeSys
-- permits one step per byte plus a bounded allowance for interrupted calls.
private def writePrefix (p : Pos) : Nat → Bytes → R Unit
  | _, [] => pure ()
  | 0, _ :: _ => failAt p "could not write to stdout"
  | fuel + 1, bs@(_ :: _) => do
    let r : Ret Nat ← liftM (FreeSys.call (PolyOp.mutate (.stream 1 bs.toByteArray none)).toSys hIo :
      FreeSys CoreCaps (Ret Nat))
    match r with
    | .ok n =>
      if n == 0 || n > bs.length then failAt p "could not write to stdout"
      else writePrefix p fuel (bs.drop n)
    | .err .EINTR => writePrefix p fuel bs
    | _ => failAt p "could not write to stdout"

private def printVals (p : Pos) (args : List Val) (nl : Bool) : R Val := do
  let s ← get
  let body := String.intercalate "\t" (args.map fun v => match v with | .byte x => unb [x] | _ => render s v)
  let allText := s.outBuf ++ body ++ (if nl then "\n" else "")
  let complete := (allText.dropEndWhile (· != '\n')).toString
  let tailText := (allText.drop complete.length).toString
  set {s with outBuf := tailText}
  let bs := b complete
  writePrefix p (bs.length + 16) bs
  return .nil

private def withSign : List Char → Bool × List Char
  | '-' :: cs => (true, cs)
  | '+' :: cs => (false, cs)
  | cs => (false, cs)

private def signedDigits? (cs : List Char) : Option Int := do
  let (neg, ds) := withSign cs
  let n ← (String.ofList ds).toNat?
  return if neg then -(Int.ofNat n) else Int.ofNat n

private def parseInteger? (s : String) : Option Int := do
  let v ← signedDigits? s.toList
  guard (-9223372036854775808 ≤ v && v ≤ 9223372036854775807)
  return v

-- Decimal significand with optional fraction and signed base-10 exponent.
private def parseFloat? (s : String) : Option Float := do
  let (neg, cs) := withSign s.toList
  let signed := fun (x : Float) => if neg then -x else x
  let spelling := (String.ofList cs).toLower
  if spelling == "nan" then return signed (0.0 / 0.0)
  if spelling == "inf" || spelling == "infinity" then return signed (1.0 / 0.0)
  let (whole, rest) := cs.span Char.isDigit
  let (frac, afterFrac) := match rest with
    | '.' :: ds => ds.span Char.isDigit
    | _ => ([], rest)
  guard (!(whole.isEmpty && frac.isEmpty))
  let ex ← match afterFrac with
    | [] => some (0 : Int)
    | mark :: ds => if mark == 'e' || mark == 'E' then signedDigits? ds else none
  let significant := (whole ++ frac).dropWhile (· == '0')
  if significant.isEmpty then return signed 0.0
  let power := ex - (Int.ofNat frac.length)
  let order := power + (Int.ofNat significant.length) - 1
  if order > 308 then return signed (1.0 / 0.0)
  if order < -324 then return signed 0.0
  let m ← (String.ofList significant).toNat?
  return Hush.Number.parse s

private def asInt (p : Pos) : Val → R Val
  | v@(.int _) => pure v
  | .float f => pure (.int f.toInt64.toInt)
  | v@(.str s) =>
    match parseInteger? s with
    | some i => pure (.int i)
    | none => invalid p v "valid integer"
  | v => typeErr p v "int, float or string"

private def asFloat (p : Pos) : Val → R Val
  | v@(.float _) => pure v
  | .int i =>
    let x : Float := OfScientific.ofScientific i.natAbs false 0
    pure (.float (if i < 0 then -x else x))
  | v@(.str s) =>
    match parseFloat? s with
    | some x => pure (.float x)
    | none => invalid p v "valid integer"
  | v => typeErr p v "int, float or string"

private def collLength (p : Pos) : Val → R Nat
  | .str x => pure (b x).length
  | .arr id => do return (obj (← get) id).items.length
  | .dict id => do return (obj (← get) id).fields.length
  | v => typeErr p v "string, array or dict"

private def checked (p : Pos) (recover : Bool) (v expected : Val) : R Val := do
  let t ← stringArg p expected
  unless ["nil","bool","int","char","float","string","array","dict","function","error"].contains t do invalid p expected "valid type"
  if t == typeName v then return v
  let msg := "type error: expected " ++ t ++ ", got " ++ typeName v ++ " (" ++ render (← get) v true ++ ")"
  if recover then return .error msg v
  else typeErr p v t

private def makeRange (p : Pos) (start stop stride : Val) : R Val := do
  let i ← intArg p start
  let endVal ← intArg p stop
  let step ← intArg p stride
  return .iter "std.range" (← alloc {items := [.int i, .int endVal, .int step]})

private def makeIter (p : Pos) (v : Val) : R Val := do
  let s ← get
  match v with
  | .arr id => return .iter "std.iter" (← alloc {fields := [("source",.arr id),("index",.int 0)]})
  | .str st => return .iter "std.iter" (← alloc {items := (b st).map Val.byte})
  | .dict id =>
    let pairs ← (obj s id).fields.mapM fun (k,w) => newDict [("key",((obj s id).keys.lookup k).getD (.str k)),("value",w)]
    return .iter "std.iter" (← alloc {items := pairs})
  | _ => typeErr p v "string, array or dict"

private def yieldValue (v : Val) : R Val := newDict [("value", v), ("finished", .bool false)]

private def finished : R Val := newDict [("finished", .bool true)]

-- An iterator's cursor is a private heap object. Do not materialize ranges,
-- and do not alias the returned iterator protocol dictionaries.
def next (name : String) (id : Nat) (p : Pos) : R Val := do
  let s ← get
  let some slot := s.heap[id]? | failAt p "invalid iterator"
  match name, slot.items with
  | "std.range", [.int i, .int stop, .int step] =>
    if (step > 0 && i < stop) || (step <= 0 && i > stop) then
      putObj id {slot with items := [.int (i + step), .int stop, .int step]}
      yieldValue (.int i)
    else finished
  | "std.iter", x :: rest =>
    putObj id {slot with items := rest}
    yieldValue x
  | "std.iter", [] =>
    if let some (.arr src) := slot.fields.lookup "source" then
      let index := match slot.fields.lookup "index" with | some (.int k) => k.toNat | _ => 0
      if let some x := (obj s src).items[index]? then
        putObj id {fields := [("source",.arr src),("index",.int (index+1 : Nat))]}
        return ← yieldValue x
    finished
  | _, _ => failAt p "invalid iterator"

private def push (p : Pos) (array value : Val) : R Val := do
  let i ← arrayArg p array
  let o := obj (← get) i
  putObj i {o with items := o.items ++ [value]}
  return .nil

private def pop (p : Pos) (array : Val) : R Val := do
  let i ← arrayArg p array
  let o := obj (← get) i
  match o.items.getLast? with
  | none => failAt p "collection is empty"
  | some v =>
    putObj i {o with items := o.items.dropLast}
    return v

-- Compare primitive payloads, not their rendering (e.g., char '1' vs int 1).
-- Heap objects and iterator cursors carry identity.
private def same : Val → Val → Bool
  | .nil, .nil => true
  | .int x, .int y => x == y
  | .bool x, .bool y => x == y
  | .byte x, .byte y => x == y
  | .float x, .float y => x == y
  | .str x, .str y | .native x, .native y => x == y
  | .arr x, .arr y | .dict x, .dict y => x == y
  | .iter x i, .iter y j => x == y && i == j
  | .closure f env, .closure g other => f.pos == g.pos && env == other
  | .error m x, .error n y => m == n && same x y
  | .bound f x, .bound g y => same f g && same x y
  | _, _ => false

private def containsVal (p : Pos) (container needle : Val) : R Val := do
  match container with
  | .arr i =>
    let s ← get
    return .bool ((obj s i).items.any fun v => Hush.Ops.same 64 s v needle)
  | .dict i =>
    let k := Hush.Ops.nameOfKey (← get) needle
    return .bool ((obj (← get) i).fields.any fun entry => entry.1 == k)
  | .str s =>
    match needle with
    | .byte c => return .bool ((b s).contains c)
    | _ => typeErr p needle "char"
  | _ => typeErr p container "string, array or dict"

private def sequenceOrder {α : Type} (cmp : α → α → Ordering) :
    List α → List α → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | x::xs, y::ys =>
    match cmp x y with | .eq => sequenceOrder cmp xs ys | ord => ord

private def rank (v : Val) : Nat :=
  ["nil","bool","char","int","float","string","array","dict","function","error"].idxOf (typeName v)

private def valOrder : Nat → St → Val → Val → Ordering
  | 0,_,_,_ => .eq
  | n+1,s,x,y => match x,y with
    | .str a,.str z => compare (b a) (b z)
    | .float a,.float z => if a.isNaN || a < z then .lt else if z.isNaN || z < a then .gt else .eq
    | .int a,.int z => compare a z
    | .byte a,.byte z => compare a z
    | .bool a,.bool z => compare a z
    | .nil,.nil => .eq
    | .arr i,.arr j => if i == j then .eq else sequenceOrder (valOrder n s) (obj s i).items (obj s j).items
    | .dict i,.dict j =>
      if i == j then .eq else
        let pairs := fun (o : Obj) => o.fields.mergeSort fun a b' => a.1 ≤ b'.1
        sequenceOrder (fun a b' => match compare a.1 b'.1 with
          | .eq => valOrder n s a.2 b'.2 | cmp => cmp) (pairs (obj s i)) (pairs (obj s j))
    | .error a v,.error z w => match compare a z with | .eq => valOrder n s v w | cmp => cmp
    | _,_ => match compare (rank x) (rank y) with
      | .eq => compare (render s x) (render s y)
      | cmp => cmp

private def sortArray (p : Pos) (array : Val) : R Val := do
  let id ← arrayArg p array
  let s ← get
  let o := obj s id
  putObj id {o with items := o.items.mergeSort (fun x y => valOrder 48 s x y != .gt)}
  return .nil

private def hasError : Nat → St → Val → Bool
  | 0, _, _ => false
  | n+1, s, v => match v with
    | .error .. => true
    | .arr i => (obj s i).items.any (hasError n s)
    | .dict i => (obj s i).fields.any fun e => hasError n s e.2
    | _ => false

private def substringVal (p : Pos) (input startVal count : Val) : R Val := do
  let s ← stringArg p input
  let i ← intArg p startVal
  let n ← intArg p count
  if i < 0 || n < 0 || (i+n).toNat > (b s).length then return .nil
  else return .str (unb (((b s).drop i.toNat).take n.toNat))

private def splitVal (p : Pos) (input separator : Val) : R Val := do
  let s ← stringArg p input
  let sep ← stringArg p separator
  let parts := if sep.isEmpty then [""] ++ ((b s).map fun x => unb [x]) ++ [""]
               else (Hush.Raw.split (b s) (b sep)).map unb
  newArray (parts.map Val.str)

private def whitespace (c : Char) : Bool :=
  let n := c.toNat
  (9 <= n && n <= 13) || [32,133,160,5760,8232,8233,8239,8287,12288].contains n || (8192 <= n && n <= 8202)

private def argsObject : R Val := do
  let s ← get
  if let some i := s.argsId then return .arr i
  let i ← alloc {items := s.argv.map Val.str}
  modify fun st => {st with argsId := some i}
  return .arr i

-- Native function names include their "std." qualifier. Fixed-arity
-- operations share arityErr; print and println are variadic.
def call (name : String) (args : List Val) (p : Pos) : R Val :=
  match name with
  | "std.print" => printVals p args false
  | "std.println" => printVals p args true
  | "std.type" => unary args p fun v => pure (.str (typeName v))
  | "std.len" => unary args p fun v => do return .int (← collLength p v)
  | "std.is_empty" => unary args p fun v => do return .bool ((← collLength p v) == 0)
  | "std.assert" => unary args p fun
      | .bool true => pure .nil
      | .bool false => failAt p "assertion failed"
      | v => typeErr p v "bool"
  | "std.panic" => unary args p fun v => do failAt p ("std.panic(" ++ render (← get) v true ++ ")")
  | "std.exit" => unary args p fun v => do
      let i ← intArg p v
      if i < 0 || i > 255 then invalid p v "valid exit code" else throw (.quit (UInt32.ofNat i.toNat))
  | "std.args" => nullary args p fun _ => argsObject
  | "std.int" => unary args p (asInt p)
  | "std.float" => unary args p (asFloat p)
  | "std.to_string" => unary args p fun v => do return .str (render (← get) v)
  | "std.bytes" => unary args p fun v => do newArray ((b (← stringArg p v)).map Val.byte)
  | "std.push" => binary args p (push p)
  | "std.pop" => unary args p (pop p)
  | "std.sort" => unary args p (sortArray p)
  | "std.contains" => binary args p (containsVal p)
  | "std.trim" => unary args p fun v => do return .str (String.ofList ((((← stringArg p v).toList.dropWhile whitespace).reverse.dropWhile whitespace).reverse))
  | "std.split" => binary args p (splitVal p)
  | "std.substr" => ternary args p (substringVal p)
  | "std.replace" => ternary args p fun s needle replacement => do
      let text ← stringArg p s
      let old ← stringArg p needle
      let newText ← stringArg p replacement
      if old.isEmpty then return .str (unb ((([] : List UInt8) :: ((b text).map fun x => [x]) ++ [[]]).intersperse (b newText)).flatten)
      else return .str (unb (((Hush.Raw.split (b text) (b old)).intersperse (b newText)).flatten))
  | "std.error" => binary args p fun msg ctx => do return .error (← stringArg p msg) ctx
  | "std.has_error" => unary args p fun v => do return .bool (hasError 128 (← get) v)
  | "std.typecheck" => binary args p (checked p false)
  | "std.try_typecheck" => binary args p (checked p true)
  | "std.range" => ternary args p (makeRange p)
  | "std.iter" => unary args p (makeIter p)
  | "std.bind" => binary args p fun receiver f =>
      if typeName f == "function" then pure (.bound f receiver)
      else typeErr p f "function"
  | _ => failAt p ("unknown builtin: " ++ name)

end Hush.Builtins

