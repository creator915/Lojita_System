import FdFind.Types
import FdFind.CliOptions
import FdFind.CliDiag
namespace FdFind.CliActions
open FdFind.Types FdFind.CliOptions FdFind.CliDiag

-- The numeric options use unsigned, base-ten machine integers. Only the
-- initial '+' is optional; whitespace, signs in the middle, etc. are errors.
private def digits (k : Key) (v : String) (acc : Nat) : List Char → Except Message Nat
  | [] => .ok acc
  | h :: t =>
    if !h.isDigit then .error (invalid k v "invalid digit found in string") else
      let n := acc * 10 + (h.toNat - '0'.toNat)
      if n > 18446744073709551615 then .error (invalid k v "number too large to fit in target type")
      else digits k v n t

private def unsigned (k : Key) (v : String) : Except Message Nat :=
  match v.toList with
  | [] => .error (invalid k v "cannot parse integer from empty string")
  | ['+'] => .error (invalid k v "invalid digit found in string")
  | '+' :: ds => digits k v 0 ds
  | ds => digits k v 0 ds

def switchOn (k : Key) (c : Config) : Except Message Config :=
  match k with
  | .hidden => .ok { c with hidden := true }
  | .noHidden => .ok { c with hidden := false }
  | .noIgnore => .ok { c with noIgnore := true }
  | .ignore => .ok { c with noIgnore := false }
  | .unrestricted => .ok { c with hidden := true, noIgnore := true }
  | .noIgnoreVcs => .ok { c with noIgnoreVcs := true }
  | .ignoreVcs => .ok { c with noIgnoreVcs := false }
  | .noRequireGit => .ok { c with noRequireGit := true }
  | .requireGit => .ok { c with noRequireGit := false }
  | .noGlobal => .ok { c with noGlobalIgnoreFile := true }
  | .noIgnoreParent => .ok { c with noIgnoreParent := true }
  | .caseSensitive => .ok { c with sensitive := some true }
  | .ignoreCase => .ok { c with sensitive := some false }
  | .glob => .ok { c with glob := true }
  | .regex => .ok { c with glob := false }
  | .fixed => .ok { c with fixed := true }
  | .absolute => .ok { c with absolute := true }
  | .relative => .ok { c with absolute := false }
  | .listDetails => .ok { c with listDetails := true }
  | .follow => .ok { c with follow := true }
  | .noFollow => .ok { c with follow := false }
  | .fullPath => .ok { c with fullPath := true }
  | .prune => .ok { c with prune := true }
  | .oneFileSystem => .ok { c with oneFileSystem := true }
  | .print0 => .ok { c with print0 := true }
  | .first => .ok { c with maxResults := some 1 }
  | .quiet => .ok { c with quiet := true }
  | .showErrors => .ok { c with showErrors := true }
  | _ => .error (missing k)

private def canonicalType : String → Option String
  | "f" | "file" => some "f"
  | "d" | "dir" | "directory" => some "d"
  | "l" | "symlink" => some "l"
  | "x" | "executable" => some "x"
  | "e" | "empty" => some "e"
  | "s" | "socket" => some "s"
  | "p" | "pipe" => some "p"
  | "c" | "char-device" => some "c"
  | "b" | "block-device" => some "b"
  | _ => none

-- Repeatable fields are built in reverse and restored once in 'inOrder'.
def withValue (k : Key) (v : String) (c : Config) : Except Message Config := do
  match k with
  | .maxDepth => return { c with maxDepth := some (← unsigned k v) }
  | .minDepth => return { c with minDepth := ← unsigned k v }
  | .exactDepth =>
    let n ← unsigned k v
    return { c with minDepth := n, maxDepth := some n }
  | .bufferTime => return { c with bufferTime := some (← unsigned k v) }
  | .completion =>
    if !v.isEmpty && !k.choices.contains v then throw (invalidChoice k v)
    return {c with completion := some v}
  | .threads =>
    let n ← unsigned k v
    if n == 0 then throw (invalid k v "number would be zero for non-zero type")
    return { c with threads := n }
  | .maxResults => return { c with maxResults := some (← unsigned k v) }
  | .batchSize => return { c with batchSize := ← unsigned k v }
  | .andPat => return { c with andPats := v :: c.andPats }
  | .exclude => return { c with excludes := v :: c.excludes }
  | .extension => return { c with extensions := v :: c.extensions }
  | .filetype =>
    match canonicalType v with
    | some t => return { c with types := t :: c.types }
    | none => throw (invalidChoice k v)
  | .size => return { c with sizes := v :: c.sizes }
  | .newer => return { c with newer := some v }
  | .older => return { c with older := some v }
  | .owner => return { c with owner := some v }
  | .format => return { c with format := some v }
  | .color | .hyperlink | .strip =>
    if !k.choices.contains v then throw (invalidChoice k v)
    if k == .color then return { c with color := v }
    else if k == .hyperlink then return { c with hyperlink := v }
    else return { c with strip := v }
  | .ignoreFile =>
    if v.isEmpty then throw (missing k)
    return { c with ignoreFiles := v :: c.ignoreFiles }
  | .ignoreContain => return { c with ignoreContain := v :: c.ignoreContain }
  | .baseDir =>
    if v.isEmpty then throw (missing k)
    return { c with baseDir := some v }
  | .searchPath | .path =>
    if v.isEmpty then throw (missing k)
    return { c with roots := v :: c.roots }
  | .separator => return { c with separator := v }
  | .pattern => return { c with pattern := v }
  | _ => throw (unexpectedValue k v [])

def inOrder (c : Config) : Config :=
  { c with roots := c.roots.reverse, andPats := c.andPats.reverse, excludes := c.excludes.reverse,
           extensions := c.extensions.reverse, types := c.types.reverse, sizes := c.sizes.reverse,
           ignoreFiles := c.ignoreFiles.reverse, ignoreContain := c.ignoreContain.reverse }

end FdFind.CliActions
