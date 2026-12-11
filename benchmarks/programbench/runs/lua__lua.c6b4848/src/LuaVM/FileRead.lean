import LuaVM.Types
import LuaVM.Number
import LuaVM.FileArgs
import LuaVM.FileStore
namespace LuaVM.FileRead
open LuaVM.Types LuaVM.FileArgs LuaVM.FileStore

inductive Format where
  | bytes (n : Nat)
  | line (keepEnd : Bool)
  | all
  | numeral

def formatArg (name : String) (i : Nat) (v : Val) : M Format := do
  match v with
  | .int _ | .float _ | .nan _ =>
    let n ← intArg name i (some v)
    if n < 0 then badArg name i "invalid format" else return .bytes n.toNat
  | _ =>
    let fmt ← textArg name i (some v)
    match fmt with
    | "*l" | "l" => return .line false
    | "*L" | "L" => return .line true
    | "*n" | "n" => return .numeral
    | "*a" | "a" => return .all
    | _ => badArg name i "invalid format"

structure Chunk where
  value : Val
  rest : List Char
  used : Nat

private def space (c : Char) := c == ' ' || (9 <= c.toNat && c.toNat <= 13)
private def decimal (c : Char) := '0' <= c && c <= '9'
private def hexDigit (c : Char) := decimal c || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F')

private def sign : List Char → List Char × List Char
  | '+' :: cs => (['+'],cs)
  | '-' :: cs => (['-'],cs)
  | cs => ([],cs)

private def radix : List Char → Bool × List Char × List Char
  | '0' :: 'x' :: cs => (true,['0','x'],cs)
  | '0' :: 'X' :: cs => (true,['0','X'],cs)
  | cs => (false,[],cs)

private def fraction (digit : Char → Bool) : List Char → Bool × List Char × List Char
  | '.' :: cs =>
    let (ds,after) := cs.span digit
    (!ds.isEmpty,'.' :: ds,after)
  | cs => (false,[],cs)

private def exponent (hex : Bool) (cs : List Char) : Bool × List Char × List Char :=
  match cs with
  | e :: es =>
    if (if hex then e == 'p' || e == 'P' else e == 'e' || e == 'E') then
      let (sg,ds) := sign es
      let (digits,after) := ds.span decimal
      (!digits.isEmpty,e :: sg ++ digits,after)
    else (true,[],cs)
  | [] => (true,[],[])

-- Scan only a Lua numeral prefix. A failed attempt still consumes whitespace
-- and characters already committed (e.g. the incomplete exponent in "1e+X").
def readNumeral (cs : List Char) : Chunk :=
  let (ws,token) := cs.span space
  let (sg,body) := sign token
  let (hex,pfx,ds) := radix body
  let digit := if hex then hexDigit else decimal
  let (whole,more) := ds.span digit
  let (hasFrac,frac,tail) := fraction digit more
  let hasDigit := !whole.isEmpty || hasFrac
  let (complete,exp,rest) := if hasDigit then exponent hex tail else (true,[],tail)
  let literal := sg ++ pfx ++ whole ++ frac ++ exp
  let v := if hasDigit && complete && literal.length <= 200 then
      (LuaVM.Number.parse (String.ofList literal)).getD .nil
    else .nil
  ⟨v,rest,ws.length + literal.length⟩

def consume : Format → List Char → Chunk
  | .numeral, cs => readNumeral cs
  | .all, cs => ⟨.str (String.ofList cs), [], cs.length⟩
  | .bytes _, [] => ⟨.nil, [], 0⟩
  | .bytes n, cs =>
    let block := cs.take n
    ⟨.str (String.ofList block), cs.drop n, block.length⟩
  | .line _, [] => ⟨.nil, [], 0⟩
  | .line keep, cs =>
    let (line,tail) := cs.span (· != '\n')
    match tail with
    | [] => ⟨.str (String.ofList line), [], line.length⟩
    | _ :: rest => ⟨.str (String.ofList line ++ (if keep then "\n" else "")), rest, line.length+1⟩

private def gather (name : String) (id : Nat) (i pos : Nat) (mode : Format) (cs : List Char)
    (acc : List Val) (more : List Val) : M (List Val) := do
  let r := consume mode cs
  let next := pos + r.used
  moveTo id next
  let acc := r.value :: acc
  if r.value.eqv .nil then return acc.reverse
  match more with
  | [] => return acc.reverse
  | v :: vs =>
    let fmt ← formatArg name i v
    gather name id (i+1) next fmt r.rest acc vs

def readArgs (name : String) (id : Nat) (h : Handle) (formats : List Val) : M (List Val) := do
  let first ← formatArg name 1 (formats.headD (.str "l"))
  if !readable h.mode then return badFD
  let some data ← contents id h | return badFD
  let pos := cursor (← get) id h
  gather name id 2 pos first (data.toList.drop pos) [] (formats.drop 1)

-- Captures live in a fresh private VM table. Keeping each argument, including nil,
-- avoids reconstructing it from a display string or the table length operator.
def makeIter (name : String) (id : Nat) (owned : Bool) (formats : List Val) : M (List Val) := do
  if formats.length > 250 then return ← badArg name 252 "too many arguments"
  let captures : List Val := .file id :: .bool owned :: formats
  let .tab tid ← allocTab (captures.zipIdx.map fun (v,i) => (.int (Int.ofNat i),v))
    | nativeError name "cannot allocate lines iterator"
  let fn := Val.native (name ++ ":" ++ toString tid)
  if owned then return [fn,.nil,.nil,.file id]
  return [fn]

def iterId? (name : String) : Option Nat :=
  if name.startsWith "io.lines:" then (name.drop 9).toString.toNat?
  else if name.startsWith "file.lines:" then (name.drop 11).toString.toNat?
  else none

def callIter (name : String) (tid : Nat) : M (List Val) := do
  let vals := (← getTab (.tab tid)).entries.map Prod.snd
  let .file id :: .bool owned :: formats := vals | nativeError name "invalid lines iterator"
  let some h := (← get).handles[id]? | nativeError name "file is already closed"
  if h.closed then return ← nativeError name "file is already closed"
  let result ← readArgs name id h formats
  if (result.headD .nil).truth then return result
  if let .nil :: .str msg :: _ := result then return ← nativeError name msg
  if owned then
    let _ ← closeHandle id h
  return []

end LuaVM.FileRead
