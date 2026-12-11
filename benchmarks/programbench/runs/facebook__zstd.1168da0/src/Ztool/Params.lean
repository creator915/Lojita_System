import Ztool.Types
import Ztool.Display
namespace Ztool.Params
open Ztool.Types Ztool.Display

-- Presets observed at the upper size boundary of each input-size class.
def presets : Array (Array (Array Nat)) := #[
  #[#[19,12,13,1,6,1,1],#[14,12,13,1,5,1,1],#[17,12,12,1,5,1,1],#[18,12,13,1,5,1,1]],
  #[#[19,13,14,1,7,0,1],#[14,14,15,1,5,0,1],#[17,12,13,1,6,0,1],#[18,13,14,1,6,0,1]],
  #[#[20,15,16,1,6,0,1],#[14,14,15,1,4,0,1],#[17,13,15,1,5,0,1],#[18,14,14,1,5,0,2]],
  #[#[21,16,17,1,5,0,2],#[14,14,15,2,4,0,2],#[17,15,16,2,5,0,2],#[18,16,16,1,4,0,2]],
  #[#[21,18,18,1,5,0,2],#[14,14,14,4,4,2,3],#[17,17,17,2,4,0,2],#[18,16,17,3,5,2,3]],
  #[#[21,18,19,3,5,2,3],#[14,14,14,3,4,4,4],#[17,16,17,3,4,2,3],#[18,17,18,5,5,2,3]],
  #[#[21,18,19,3,5,4,4],#[14,14,14,4,4,8,5],#[17,16,17,3,4,4,4],#[18,18,19,3,5,4,4]],
  #[#[21,19,20,4,5,8,4],#[14,14,14,6,4,8,5],#[17,16,17,3,4,8,5],#[18,18,19,4,4,4,4]],
  #[#[21,19,20,4,5,16,5],#[14,14,14,8,4,8,5],#[17,16,17,4,4,8,5],#[18,18,19,4,4,8,5]],
  #[#[22,20,21,4,5,16,5],#[14,15,14,5,4,8,6],#[17,16,17,5,4,8,5],#[18,18,19,5,4,8,5]],
  #[#[22,21,22,5,5,16,5],#[14,15,14,9,4,8,6],#[17,16,17,6,4,8,5],#[18,18,19,6,4,8,5]],
  #[#[22,21,22,6,5,16,5],#[14,15,14,3,4,12,7],#[17,17,17,5,4,8,6],#[18,18,19,5,4,12,6]],
  #[#[22,22,23,6,5,32,5],#[14,15,14,4,3,24,7],#[17,18,17,7,4,12,6],#[18,19,19,7,4,12,6]],
  #[#[22,22,22,4,5,32,6],#[14,15,14,5,3,32,8],#[17,18,17,3,4,12,7],#[18,18,19,4,4,16,7]],
  #[#[22,22,23,5,5,32,6],#[14,15,15,6,3,64,8],#[17,18,17,4,3,32,7],#[18,18,19,4,3,32,7]],
  #[#[22,23,23,6,5,32,6],#[14,15,15,7,3,256,8],#[17,18,17,6,3,256,7],#[18,18,19,6,3,128,7]],
  #[#[22,22,22,5,5,48,7],#[14,15,15,5,3,48,9],#[17,18,17,6,3,128,8],#[18,19,19,6,3,128,8]],
  #[#[23,23,22,5,4,64,7],#[14,15,15,6,3,128,9],#[17,18,17,8,3,256,8],#[18,19,19,8,3,256,8]],
  #[#[23,23,22,6,3,64,8],#[14,15,15,7,3,256,9],#[17,18,17,10,3,512,8],#[18,19,19,6,3,128,9]],
  #[#[23,24,22,7,3,256,9],#[14,15,15,8,3,256,9],#[17,18,17,5,3,256,9],#[18,19,19,8,3,256,9]],
  #[#[25,25,23,7,3,256,9],#[14,15,15,8,3,512,9],#[17,18,17,7,3,512,9],#[18,19,19,10,3,512,9]],
  #[#[26,26,24,7,3,512,9],#[14,15,15,9,3,512,9],#[17,18,17,9,3,512,9],#[18,19,19,12,3,512,9]],
  #[#[27,27,25,9,3,999,9],#[14,15,15,10,3,999,9],#[17,18,17,11,3,999,9],#[18,19,19,13,3,999,9]]
]

def params (level : Int) (size : Nat) : Array Nat := Id.run do
  let i := if level < 0 then 0 else if level == 0 then 3 else min 22 level.toNat
  let bucket := if size == 0 || size>262144 then 0 else if size<=16384 then 1 else if size<=131072 then 2 else 3
  let mut a := ((presets[i]?.getD #[])[bucket]?).getD #[]
  if size > 0 then
    let log := max 6 ((size-1).log2 + (if size<=1 then 0 else 1))
    a := a.setIfInBounds 0 (min (a[0]?.getD 0) (max 10 log))
    a := a.setIfInBounds 1 (min (a[1]?.getD 0) (log + (if a[6]?.getD 0 >= 6 then 1 else 0)))
    a := a.setIfInBounds 2 (min (a[2]?.getD 0) (log+1))
  if level < 0 then a := a.setIfInBounds 5 level.natAbs
  return a

def bytesParam (s : String) : Nat :=
  let digits := s.toList.takeWhile Char.isDigit
  let n := ((String.ofList digits).toNat?).getD 0
  match (s.toList.drop digits.length).head? with
  | some 'K' => n*1024
  | some 'M' => n*1048576
  | _ => n

def bounds (key : String) : Nat × Nat :=
  match key with
  | "wlog" | "windowLog" => (10,31)
  | "clog" | "chainLog" | "hlog" | "hashLog" | "lhlog" | "ldmHashLog" => (6,30)
  | "slog" | "searchLog" => (1,30)
  | "mml" | "minMatch" => (3,7)
  | "strat" | "strategy" => (1,9)
  | "tlen" | "targetLength" => (1,131072)
  | "lmml" | "ldmMinMatch" => (4,4096)
  | "lblog" | "ldmBucketSizeLog" => (1,8)
  | "lhrlog" | "ldmHashRateLog" => (1,25)
  | _ => (0,4294967295)

def invalid (args : List String) : Bool := Id.run do
  for a in args.takeWhile (· != "--") do
    if a.startsWith "--zstd=" then
      for part in (a.drop 7).toString.splitOn "," do
        let kv := part.splitOn "="
        let (lo,hi) := bounds (kv.head?.getD "")
        let v := bytesParam (kv[1]?.getD "")
        if v != 0 && (v < lo || v > hi) then return true
  return false


def overrideValue (args : List String) (keys : List String) (dflt : Nat) : Nat := Id.run do
  let mut n := dflt
  for a in args.takeWhile (· != "--") do
    if a.startsWith "--zstd=" then
      for part in (a.drop 7).toString.splitOn "," do
        let kv := part.splitOn "="
        if keys.contains (kv.head?.getD "") then
          let v := bytesParam (kv[1]?.getD "")
          n := if v == 0 then dflt else v
  return n

def description (o : Options) (name : String) (size : Option Nat) (showParams : Bool) : String := Id.run do
  let a := params o.level (size.getD 0)
  let v (n : Nat) := toString (a[n]?.getD 0)
  if showParams then
    let strat := (#["","fast","dfast","greedy","lazy","lazy2","btlazy2","btopt","btultra","btultra2"] : Array String)[a[6]?.getD 0]?.getD ""
    let label := match size with | none => "src size unknown" | some n => toString n ++ " bytes"
    return srcName name ++ " (" ++ label ++ ")\n - windowLog     : " ++ v 0 ++ "\n - chainLog      : " ++ v 1 ++ "\n - hashLog       : " ++ v 2 ++ "\n - searchLog     : " ++ v 3 ++ "\n - minMatch      : " ++ v 4 ++ "\n - targetLength  : " ++ v 5 ++ "\n - strategy      : ZSTD_" ++ strat ++ " (" ++ v 6 ++ ")\n"
  let v (n : Nat) :=
    let keys := ((#[["wlog","windowLog"],["clog","chainLog"],["hlog","hashLog"],["slog","searchLog"],["mml","minMatch"],["tlen","targetLength"],["strat","strategy"]] : Array (List String))[n]?).getD []
    let x := overrideValue o.args keys (a[n]?.getD 0)
    toString (if n == 0 then o.longLog.getD x else x)
  return "--zstd=wlog=" ++ v 0 ++ ",clog=" ++ v 1 ++ ",hlog=" ++ v 2 ++ ",slog=" ++ v 3 ++ ",mml=" ++ v 4 ++ ",tlen=" ++ v 5 ++ ",strat=" ++ v 6 ++ "\n"

end Ztool.Params
