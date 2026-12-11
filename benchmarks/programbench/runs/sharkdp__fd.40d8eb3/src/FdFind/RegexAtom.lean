import FdFind.CharSets
import FdFind.RxMachine
import FdFind.PatternInput
namespace FdFind.RegexAtom
open FdFind.CharSets FdFind.RxMachine FdFind.PatternInput

structure Flags where
  sensitive : Bool := true
  multiline : Bool := false
  dotAll : Bool := true
  crlf : Bool := false
  unicode : Bool := true
  extended : Bool := false
  deriving Inhabited

def Flags.fold (f : Flags) (p : Pred) : Pred :=
  if f.unicode then folded f.sensitive p else if f.sensitive then p
  else fun c => p c || p c.toUpper || p c.toLower

def Flags.lit (f : Flags) (c : Char) : Pred :=
  if f.unicode then literal f.sensitive c else if f.sensitive then (· == c)
  else fun x => x.toLower == c.toLower

def Flags.dot (f : Flags) : Pred :=
  fun c => f.dotAll || (c != '\n' && (!f.crlf || c != '\r'))

def Flags.bol (f : Flags) : BoundaryTest := fun prev next =>
  prev.isNone || (f.multiline && (prev == some '\n' ||
    (f.crlf && prev == some '\r' && next != some '\n')))

def Flags.eol (f : Flags) : BoundaryTest := fun prev next =>
  next.isNone || (f.multiline && ((next == some '\n' && (!f.crlf || prev != some '\r')) ||
    (f.crlf && next == some '\r')))

def skipSpace (a : Source) (i : Nat) (f : Flags) : Nat :=
  if f.extended then go (a.size-i+1) i else i
where
  go : Nat → Nat → Nat
    | 0, j => j
    | fuel+1, j =>
      let k := scan a j whitespace
      if atChar a k '#' then go fuel (scan a (k+1) (· != '\n')) else k

inductive Item where
  | scalar (c : Char)
  | set (p : Pred)
  | assertion (q : BoundaryTest)

def Item.expr (item : Item) (f : Flags) : Expr :=
  match item with
  | .scalar c => .eat (f.lit c)
  | .set p => .eat p
  | .assertion q => .guardPos q

private def bumpHex (text : String) : Option Nat :=
  text.toList.foldlM (fun n c => (hexValue c).map (fun d => 16*n+d)) 0

private def hexEscape (a : Source) (i count : Nat) : Parsed (Item × Nat) := do
  let braced := atChar a (i+2) '{'
  let begin := if braced then i+3 else i+2
  let j := scan a begin (fun c => (hexValue c).isSome)
  let stop := if braced then j else min j (begin+count)
  if braced && !atChar a j '}' then
    if j == a.size then bad i j "incomplete escape sequence, reached end of pattern prematurely"
    else bad j (j+1) "invalid hexadecimal digit"
  else if !braced && stop < begin+count then
    if stop == a.size then bad i stop "incomplete escape sequence, reached end of pattern prematurely"
    else bad stop (stop+1) "invalid hexadecimal digit"
  else if stop == begin then bad i (stop+1) "hexadecimal literal empty"
  else
    let some n := bumpHex (segment a begin stop) | bad begin stop "invalid hexadecimal digit"
    let next := if braced then stop+1 else stop
    if n > 0x10FFFF || between n 0xD800 0xDFFF then
      bad i next "hexadecimal literal is not a Unicode scalar value"
    else return (.scalar (Char.ofNat n), next)

private def unicodeProperty (a : Source) (i : Nat) (f : Flags) (neg : Bool) :
    Parsed (Item × Nat) := do
  let (name,next) ← if atChar a (i+2) '{' then do
      let j := scan a (i+3) (· != '}')
      if j == a.size then bad i j "invalid Unicode character class"
      else pure (segment a (i+3) j, j+1)
    else do
      let some c := peek a (i+2) | bad i (i+2) "incomplete escape sequence, reached end of pattern prematurely"
      pure (String.singleton c, i+3)
  if !f.unicode then bad i next "Unicode not allowed here"
  else
    let invert := name.startsWith "^"
    let name := if invert then (name.drop 1).toString else name
    let some p := property? name | bad i next "Unicode property not found"
    let p := f.fold p
    return (.set (if neg != invert then fun c => !p c else p), next)

private def bound (f : Flags) (kind : String) : BoundaryTest := fun prev next =>
  let p := if f.unicode then word else asciiWord
  let l := prev.any p
  let r := next.any p
  match kind with
  | "start" => !l && r
  | "end" => l && !r
  | "start-half" => !l
  | "end-half" => !r
  | "not" => l == r
  | _ => l != r

private def incomplete := "incomplete escape sequence, reached end of pattern prematurely"

def escape (a : Source) (i : Nat) (f : Flags) (inClass : Bool) : Parsed (Item × Nat) := do
  let some c := peek a (i+1) | bad i (i+1) incomplete
  let next := i+2
  match c with
  | 'a' => return (.scalar (Char.ofNat 7),next)
  | 'f' => return (.scalar (Char.ofNat 12),next)
  | 't' => return (.scalar '\t',next)
  | 'n' => return (.scalar '\n',next)
  | 'r' => return (.scalar '\r',next)
  | 'v' => return (.scalar (Char.ofNat 11),next)
  | 'x' => hexEscape a i 2
  | 'u' => hexEscape a i 4
  | 'U' => hexEscape a i 8
  | 'p' | 'P' => unicodeProperty a i f (c == 'P')
  | _ =>
    if let some p := perl? f.unicode c then return (.set p,next)
    if !inClass then
      match c with
      | 'A' => return (.assertion (fun p _ => p.isNone),next)
      | 'z' => return (.assertion (fun _ n => n.isNone),next)
      | '<' => return (.assertion (bound f "start"),next)
      | '>' => return (.assertion (bound f "end"),next)
      | 'B' => return (.assertion (bound f "not"),next)
      | 'b' =>
        if atChar a next '{' && (peek a (next+1)).any Char.isAlpha then
          let j := scan a (next+1) (· != '}')
          let kind := segment a (next+1) j
          if atChar a j '}' && ["start","end","start-half","end-half"].contains kind then
            return (.assertion (bound f kind),j+1)
          else bad (next+1) j "unrecognized special word boundary assertion, valid choices are: start, end, start-half or end-half"
        else return (.assertion (bound f ""),next)
      | _ => pure ()
    if c.isDigit then bad i next "backreferences are not supported"
    else if c.toNat < 128 && !c.isAlphanum then return (.scalar c,next)
    else bad i next "unrecognized escape sequence"

end FdFind.RegexAtom
