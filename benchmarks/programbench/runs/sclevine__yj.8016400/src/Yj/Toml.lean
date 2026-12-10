import Yj.Types
import Yj.TomlText
import Yj.TomlScalar
import Yj.TomlTable
import Yj.TomlEmit
namespace Yj.Toml

open Yj.Types Yj.TomlText Yj.TomlTable

def insertAt (line : Nat) (op : Action) (ks : List String) (known : Nat)
    (rev : List String) (root : Node) : P Node :=
  match Yj.TomlTable.insert op ks known rev root with
  | .ok node => pure node
  | .error msg => failAt line msg

def arraySep : String := "expected a comma (',') or array terminator (']'), but got "
def inlineNewline : String := "newlines not allowed within inline tables"
def inlineSep : String := "expected a comma or an inline table terminator '}', but got "

mutual
  def value : Nat → P Val
    | 0 => failHere "unterminated value"
    | n+1 => do
      skipH
      let some c ← peek | failEnd "unexpected EOF; expected value"
      if c == '"' || c == '\'' then return .str (← quoted c true)
      if c == '[' then
        bump
        return ← arrayValues n []
      if c == '{' then
        bump; skipH
        if ← eat '}' then return .obj []
        return ← inlineEntries n emptyTab (← get).ctx
      Yj.TomlScalar.readScalar

  def arrayValues : Nat → List Val → P Val
    | 0, _ => failHere "unterminated array"
    | n+1, acc => do
      skipLayout
      if ← eat ']' then return .arr acc.reverse
      if (← peek) == some ',' then failHere "unexpected comma"
      let v ← value n
      skipLayout
      if ← eat ',' then return ← arrayValues n (v :: acc)
      if ← eat ']' then return .arr (v :: acc).reverse
      let some c ← peek | failEnd (arraySep ++ "end of file")
      failHere (arraySep ++ showRune c)

  def inlineEntries : Nat → Node → List String → P Val
    | 0, _, _ => failHere "unterminated inline table"
    | n+1, root, parent => do
      if (← peek) == some '\n' then failHere inlineNewline
      let st ← get
      let ks ← keyPath
      equalsSign
      setCtx (parent ++ ks)
      let v ← value n
      let tab ← insertAt st.line (.assign v) ks 0 parent.reverse root
      skipH
      if ← eat '}' then
        setCtx parent
        return materialize st.budget tab
      if ← eat ',' then
        skipH
        if (← peek) == some '}' then failHere "trailing comma not allowed in inline tables"
        return ← inlineEntries n tab parent
      let some c ← peek | failEnd (inlineSep ++ "end of file")
      if c == '\n' then failHere inlineNewline
      failHere (inlineSep ++ showRune c ++ " instead")
end

def finishItem : P Unit := do
  skipH
  match ← peek with
  | none | some '\n' | some '#' => pure ()
  | some c =>
    failHere ("expected a top-level item to end with a newline, comment, or EOF, but got " ++
      showRune c ++ " instead")

-- The first ']' terminates the path; an array header then needs a separate
-- closing delimiter. EOF after a component is not a missing component.
def closeName (extra : Bool) : P Unit := do
  let expected := if extra then "expected end of table array name delimiter ']'"
                  else "expected '.' or ']' to end table name"
  let some c ← peek | failEnd (expected ++ ", but got '\\x00' instead")
  if c != ']' then failRead (expected ++ ", but got " ++ showRune c ++ " instead")
  bump

def document : Nat → Node → List String → P Val
  | 0, _, _ => failHere "unterminated document"
  | n+1, root, current => do
    skipLayout
    let s ← get
    if s.cs.isEmpty then return materialize s.budget root
    if ← eat '[' then
      setCtx current
      let array ← eat '['
      let ks ← keyPath true
      closeName false
      if array then closeName true
      let tab ← match Yj.TomlTable.insert (if array then .append else .declare) ks 0 [] root with
        | .ok tab => pure tab
        | .error msg => do
          if !msg.endsWith "as a hash." then setCtx ks.dropLast
          failAt s.line msg
      setCtx ks
      finishItem
      return ← document n tab ks
    let ks ← keyPath
    equalsSign
    let full := current ++ ks
    setCtx full
    let v ← value s.budget
    let tab ← insertAt s.line (.assign v) full current.length [] root
    setCtx current
    finishItem
    document n tab current

def parse (_opts : Opts) (s : String) : Except String Val := do
  let cs := (s.replace "\r\n" "\n").toList
  let cs := if (cs.head?.map Char.toNat) == some 0xfeff then cs.drop 1 else cs
  let budget := 3*cs.length+16
  let (v, _) ← document budget emptyTab [] {cs, budget}
  pure v

def write (opts : Opts) (v : Val) : Except String String := Yj.TomlEmit.encode opts v

end Yj.Toml
