import Ztool.Types
namespace Ztool.TrainCorpus
open Ztool.Types

inductive Method where
  | fast | cover | legacy
  deriving BEq, Inhabited

structure Config where
  method : Method := .fast
  maxSize : Nat := 112640
  dictID : Nat := 0
  chunk : Nat := 0
  k : Nat := 0
  d : Nat := 8
  hashLog : Nat := 20
  steps : Nat := 4
  percent : Nat := 75
  accel : Nat := 1
  selectivity : Nat := 9
  shrink : Option Nat := none
  deriving Inhabited

def number (s : String) (suffixes : Bool := false) : Except String Nat := do
  let chars := s.toList
  let digits := chars.takeWhile Char.isDigit
  let some n := (String.ofList digits).toNat? | throw "Incorrect parameters"
  let rest := (String.ofList (chars.drop digits.length)).toLower
  let scale ← if rest.isEmpty then pure 1 else if !suffixes then throw "Incorrect parameters" else
    match rest with
    | "b" => pure 1
    | "k" | "kb" | "kib" => pure 1024
    | "m" | "mb" | "mib" => pure (1024*1024)
    | "g" | "gb" | "gib" => pure (1024*1024*1024)
    | _ => throw "Incorrect parameters"
  if n * scale > 0xffffffff then throw "Incorrect parameters"
  return n * scale

def trainParam (cfg : Config) (s : String) : Except String Config := do
  if s == "shrink" && cfg.method != .legacy then return {cfg with shrink := some 1}
  match s.splitOn "=" with
  | [name, val] =>
    let n ← number val
    match name, cfg.method with
    | "selectivity", .legacy => return {cfg with selectivity := n}
    | _, .legacy => throw "Incorrect parameters"
    | "k", _ => return {cfg with k := n}
    | "d", _ => return {cfg with d := n}
    | "split", _ => return {cfg with percent := if n == 0 then cfg.percent else n}
    | "steps", _ => return {cfg with steps := if n == 0 then 40 else n}
    | "shrink", _ => return {cfg with shrink := some n}
    | "f", .fast => return {cfg with hashLog := if n == 0 then 20 else n}
    | "accel", .fast => return {cfg with accel := max 1 n}
    | _, _ => throw "Incorrect parameters"
  | _ =>
    if cfg.method == .legacy then return {cfg with selectivity := ← number s}
    throw "Incorrect parameters"

def trainer (cfg : Config) (name arg : String) : Except String Config := do
  let base : Config := {dictID := cfg.dictID, maxSize := cfg.maxSize, chunk := cfg.chunk}
  let init := match name with
    | "--train-cover" => {base with method := .cover, steps := 40, d := 0, percent := 100}
    | "--train-fastcover" => {base with steps := 40, d := 0}
    | "--train-legacy" => {base with method := .legacy, percent := 100}
    | _ => base
  if arg.isEmpty then return init
  (arg.splitOn ",").foldlM trainParam init

def scalar (cfg : Config) (key val : String) : Except String Config := do
  let n ← number val (key != "--dictID")
  if key == "--maxdict" then return {cfg with maxSize := n}
  if key == "--dictID" then return {cfg with dictID := n}
  return {cfg with chunk := n}

def parse (cfg : Config) : List String → Except String Config
  | [] => .ok cfg
  | "--" :: _ => .ok cfg
  | "-o" :: _ :: args => parse cfg args
  | a :: args => do
    let key := (a.splitOn "=").headD a
    let val := (a.drop (key.length + 1)).toString
    if key == "--maxdict" || key == "--dictID" || key == "--split" then
      if a == key then
        match args with
        | [] => throw "Incorrect parameters"
        | v :: tail => parse (← scalar cfg key v) tail
      else parse (← scalar cfg key val) args
    else if key == "--train" || key == "--train-cover" ||
            key == "--train-fastcover" || key == "--train-legacy" then
      parse (← trainer cfg key val) args
    else parse cfg args

abbrev Inputs := List (String × Except String Data)

def shuffle (files : Inputs) := Id.run do
  let mut a := files.toArray
  let mut state : UInt32 := 62
  for i in [:a.size] do
    let j := i + state.toNat % (a.size-i)
    state := state * 1664525 + 1013904223
    a := a.swapIfInBounds i j
  return a

structure Sample where
  bytes : Data := #[]
  start : Nat := 0
  size : Nat := 0
  deriving Inhabited

def Sample.atByte (s : Sample) (i : Nat) := s.bytes[s.start+i]?.getD 0

structure Corpus where
  train : Array Sample := #[]
  test : Array Sample := #[]
  trainCount : Nat := 0
  count : Nat := 0
  trainSize : Nat := 0
  totalSize : Nat := 0
  firstFile : String := ""
  problem : Option (String × String) := none
  deriving Inhabited

def ceilDiv (n d : Nat) := (n+d-1)/d

-- Return bounded, evenly spaced views rather than copying every chunk.
-- 'ordinal' is within the whole partition, 'localBase' within this file.
def takeViews (dst : Array Sample) (data : Data) (width localBase ordinal amount stride limit : Nat) :
    Array Sample := Id.run do
  let skip := (stride - ordinal % stride) % stride
  let mut dst := dst
  for j in [:ceilDiv (amount-skip) stride] do
    let i := skip + j*stride
    let lo := (localBase + i)*width
    let size := min (data.size-lo) width
    let used := min size limit
    let shift := ((ordinal+i)*2654435761) % (size-used+1)
    dst := dst.push ⟨data,lo+shift,used⟩
  return dst

def collect (files : Inputs) (cfg : Config) : Corpus := Id.run do
  let a := shuffle files
  let mut c : Corpus := {}
  for (name, item) in a do
    match item with
    | .error why => if c.problem.isNone then c := {c with problem := some (name,why)}
    | .ok data =>
      if data.size > 0 then
        let width := if cfg.chunk == 0 then data.size else cfg.chunk
        c := {c with count := c.count + ceilDiv data.size width,
                     totalSize := c.totalSize + data.size,
                     firstFile := if c.count == 0 then name else c.firstFile}
  let tr := c.count * min cfg.percent 100 / 100
  let te := c.count - tr
  let ts := max 1 (ceilDiv tr 32768)
  let es := max 1 (ceilDiv te 16384)
  let tLimit := min 131072 (max 256 (8388608 / max 1 (ceilDiv tr ts)))
  let eLimit := min 131072 (max 256 (2097152 / max 1 (ceilDiv te es)))
  let mut train := #[]
  let mut test := #[]
  let mut n := 0
  let mut trained := 0
  for (_,item) in a do
    if let .ok data := item then
      if data.size > 0 then
        let width := if cfg.chunk == 0 then data.size else cfg.chunk
        let count := ceilDiv data.size width
        let tc := min count (tr-n)
        trained := trained + min data.size (tc*width)
        train := takeViews train data width 0 n tc ts tLimit
        test := takeViews test data width tc (n+tc-tr) (count-tc) es eLimit
        n := n + count
  return {c with train := train, test := test, trainCount := tr, trainSize := trained}

end Ztool.TrainCorpus
