import LojitaCtx.Posix.Types
namespace FdFind.Types
open LojitaCtx.Posix

structure Config where
  pattern : String := ""
  roots : List String := []
  andPats : List String := []
  glob : Bool := false
  fixed : Bool := false
  sensitive : Option Bool := none
  fullPath : Bool := false
  hidden : Bool := false
  noIgnore : Bool := false
  noIgnoreVcs : Bool := false
  noRequireGit : Bool := false
  noIgnoreParent : Bool := false
  follow : Bool := false
  oneFileSystem : Bool := false
  prune : Bool := false
  excludes : List String := []
  ignoreFiles : List String := []
  noGlobalIgnoreFile : Bool := false
  ignoreContain : List String := []
  minDepth : Nat := 0
  maxDepth : Option Nat := none
  extensions : List String := []
  types : List String := []
  sizes : List String := []
  newer : Option String := none
  older : Option String := none
  owner : Option String := none
  absolute : Bool := false
  baseDir : Option String := none
  strip : String := "auto"
  separator : String := "/"
  print0 : Bool := false
  color : String := "auto"
  hyperlink : String := "never"
  format : Option String := none
  quiet : Bool := false
  showErrors : Bool := false
  maxResults : Option Nat := none
  cmd : List String := []
  batch : Bool := false
  batchSize : Nat := 0
  listDetails : Bool := false
  threads : Nat := 0
  bufferTime : Option Nat := none
  completion : Option String := none
  deriving Inhabited, Repr

structure Message where
  code : UInt32
  out : String := ""
  err : String := ""
  deriving Inhabited, Repr

structure RunEnv where
  cwd : String
  env : List (String × String)
  tty : Bool
  hostname : String
  nowNs : Nat
  deriving Inhabited, Repr

def RunEnv.var (rt : RunEnv) (key : String) : Option String :=
  (rt.env.find? (fun p => p.1 == key)).map Prod.snd

structure Entry where
  path : String
  absPath : String
  name : String
  stat : StatObs
  target : Option StatObs := none
  deriving Inhabited, Repr

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
-- POSIX names are bytes, not necessarily UTF-8. Encode ill-formed bytes
-- in a reserved scalar range while computing path views, escaping valid
-- occurrences of the range as well. The system-call boundary reverses it.
private def marker := Char.ofNat 0xF0000
private def reserved (c : Char) : Bool := c.toNat >= 0xF0000 && c.toNat <= 0xF01FF
private def quoteChar (c : Char) : List Char := if reserved c then [marker, c] else [c]
private def opaqueByte (b : UInt8) : Char := Char.ofNat (0xF0100 + b.toNat)
private def singleChar (bs : Bytes) : Option Char := do
  let s ← String.fromUTF8? bs.toByteArray
  let [c] := s.toList | none
  return c

private def decodeName : Nat → Bytes → List Char
  | 0, rest => rest.map opaqueByte
  | _+1, [] => []
  | n+1, a :: rest =>
    if a < 128 then Char.ofNat a.toNat :: decodeName n rest else
    match rest with
    | b :: tail =>
      if a < 224 then
        match singleChar [a,b] with
        | some c => quoteChar c ++ decodeName n tail
        | none => opaqueByte a :: decodeName n rest
      else match tail with
        | c :: more =>
          if a < 240 then
            match singleChar [a,b,c] with
            | some k => quoteChar k ++ decodeName n more
            | none => opaqueByte a :: decodeName n rest
          else match more with
            | d :: ds =>
              match singleChar [a,b,c,d] with
              | some k => quoteChar k ++ decodeName n ds
              | none => opaqueByte a :: decodeName n rest
            | [] => opaqueByte a :: decodeName n rest
        | [] => opaqueByte a :: decodeName n rest
    | [] => [opaqueByte a]

def str (bs : Bytes) : String :=
  match String.fromUTF8? bs.toByteArray with
  | some s => if s.toList.any reserved then String.ofList (s.toList.flatMap quoteChar) else s
  | none => String.ofList (decodeName bs.length bs)

private def encodeName : List Char → Bytes
  | [] => []
  | a :: rest =>
    if a == marker then
      match rest with
      | b :: bs => (String.singleton b).toUTF8.data.toList ++ encodeName bs
      | [] => (String.singleton a).toUTF8.data.toList
    else if a.toNat >= 0xF0100 && a.toNat <= 0xF01FF then
      (a.toNat - 0xF0100).toUInt8 :: encodeName rest
    else (String.singleton a).toUTF8.data.toList ++ encodeName rest

def bytes (s : String) : Bytes :=
  if s.toList.any reserved then encodeName s.toList else s.toUTF8.data.toList
def joinPath (a b : String) : String :=
  if a.isEmpty then b else if b.isEmpty then a else if a.endsWith "/" then a ++ b else a ++ "/" ++ b

end FdFind.Types
