import Sloth.Types
import Sloth.DebugChars
import LojitaCtx.Posix.Types
namespace Sloth.ModelText

open Sloth.Types

def space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
  (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
  n == 0x205f || n == 0x3000

def trimChars (cs : List Char) :=
  ((cs.dropWhile space).reverse.dropWhile space).reverse

def trim (s : String) := String.ofList (trimChars s.toList)

-- Preserve the position of an invalid UTF-8 line in the parse. On valid
-- input, do the byte-to-string conversion just once for the whole file.
def linesOfBytes (bytes : LojitaCtx.Posix.Bytes) : List (Option String) :=
  match String.fromUTF8? bytes.toByteArray with
  | some s => (s.splitOn "\n").map some
  | none => (bytes.splitOn (10 : UInt8)).map fun bs => String.fromUTF8? bs.toByteArray

def fields (s : String) : List String :=
  go s.toList [] []
where
  go : List Char → List Char → List String → List String
    | [], [], words => words.reverse
    | [], word, words => (String.ofList word.reverse :: words).reverse
    | c :: cs, word, words =>
      if space c then
        go cs [] (if word.isEmpty then words else String.ofList word.reverse :: words)
      else go cs (c :: word) words

def afterKey (s : String) : String :=
  String.ofList <| trimChars <| (s.toList.dropWhile space).dropWhile (!space ·)

def scalar (s : String) : Option Float :=
  (decimal s).map fun d => d.toFloat32.toFloat

def vec : List String → Option Vec
  | x :: y :: z :: _ => do return ⟨← scalar x, ← scalar y, ← scalar z⟩
  | _ => none

def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then n + 48 else n - 10 + 97)

def hexCode (n : Nat) : String :=
  let l := ([5,4,3,2,1,0] : List Nat).map (fun i => hexDigit (n / 16^i % 16))
  let t := l.dropWhile (· == '0')
  if t.isEmpty then "0" else String.ofList t

def debugChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _ =>
    let n := c.toNat
    if n == 0 then "\\0"
    else if DebugChars.needsEscape c then
      "\\u{" ++ hexCode n ++ "}"
    else String.singleton c

def debugString (s : String) :=
  "\"" ++ String.join (s.toList.map debugChar) ++ "\""

def loadError (file why : String) : Panic :=
  ⟨"src/inputs.rs:126:39",
    "called `Result::unwrap()` on an `Err` value: " ++
    debugString ("filename: [" ++ file ++ "] couldn't load, " ++ why)⟩

def badMaterials (reason : String) : Panic :=
  ⟨"src/inputs.rs:112:39", "Expected to have materials.: " ++ reason⟩

def extension (file : String) : Option String := do
  let name ← ((file.splitOn "/").filter (fun p => !p.isEmpty && p != ".")).getLast?
  if name == ".." then none
  else
    match (name.splitOn ".").reverse with
    | _ :: [""] => none
    | ext :: _ :: _ => some ext.toLower
    | _ => none

def sibling (file child : String) : String :=
  if child.startsWith "/" then child
  else String.ofList ((file.toList.reverse.dropWhile (· != '/')).reverse) ++ child

end Sloth.ModelText
