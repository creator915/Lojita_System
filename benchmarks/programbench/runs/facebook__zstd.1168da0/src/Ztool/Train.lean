import Ztool.Types
import Ztool.TrainCorpus
import Ztool.TrainCover
import Ztool.TrainBuilder
namespace Ztool.Train
open Ztool.Types Ztool.TrainCorpus Ztool.TrainCover Ztool.TrainBuilder

def outputName (o : Options) : String := o.output.getD "dictionary"

private def countWarning :=
  "!  Warning : nb of samples too low for proper processing !\n" ++
  "!  Please provide _one file per sample_.\n" ++
  "!  Alternatively, split file(s) into fixed-size samples, with --split=#\n"

private def sizeWarning :=
  "!  Warning : data size of samples too small for target dictionary size \n" ++
  "!  Samples should be about 100x larger than target dictionary size \n"

private def clear (n : Nat) := "\r" ++ String.ofList (List.replicate n ' ') ++ "\r"

private def say (o : Options) (v : Int) (s : String) :=
  if o.verbosity >= v then s else ""

-- Six places, round-to-nearest (ties to even), with no locale dependence.
private def decimalRatio (n d : Nat) :=
  let exact := n*1000000
  let floor := exact/d
  let rem := 2*(exact%d)
  let rounded := if rem > d || (rem == d && floor%2 == 1) then floor+1 else floor
  let frac := toString (rounded%1000000)
  toString (rounded/1000000) ++ "." ++ String.ofList (List.replicate (6-frac.length) '0') ++ frac

private def ratioWarning (size cap : Nat) :=
  s!"WARNING: The maximum dictionary size {cap} is too large compared to the source size {size}! " ++
  s!"size(source)/size(dictionary) = {decimalRatio size cap}, but it should be >= 10! " ++
  "This may lead to a subpar dictionary! We recommend training on sources at least 10x, " ++
  "and preferably 100x the size of the dictionary! \n"

private def failed (o : Options) (err why : String) : Message × Option Data :=
  (⟨1,"",err ++ say o 1 ("dictionary training failed : " ++ why ++ " \n")⟩,none)

private def reportParams (cfg : Config) (p : Params) :=
  let kAndD := s!"k={p.k}\nd={p.d}\n"
  let search := s!"steps={cfg.steps}\nsplit={cfg.percent}\n"
  if cfg.method == .fast then
    kAndD ++ s!"f={cfg.hashLog}\n" ++ search ++ s!"accel={cfg.accel}\n"
  else kAndD ++ search

-- The CLI owns file I/O and the final save. No dictionary is returned on
-- any failure, so the caller need not create or truncate a partial output.
def run (o : Options) (files : List (String × Except String Data)) : Message × Option Data := Id.run do
  let .ok cfg := parse {} o.args | return (⟨1,"","Incorrect parameters\n"⟩,none)
  let c := collect files cfg
  let mut err := say o 3 "Shuffling input files\n"
  if c.count < 5 then
    err := err ++ say o 2 countWarning ++ "Error 14 : nb of samples too low\n"
    return (⟨14,"",err⟩,none)
  if c.totalSize < 8*cfg.maxSize then err := err ++ say o 2 sizeWarning
  err := err ++ say o 2 ("Loading " ++ c.firstFile ++ "...       \r" ++ clear 79)
  if let some (name,why) := c.problem then
    return (⟨1,"",err ++ s!"{name}: {why}\n"⟩,none)
  if cfg.maxSize < 256 then
    err := err ++ say o 1 "dictBufferCapacity must be at least 256\n"
    return failed o err "Destination buffer is too small"
  let nTrials := (kValues cfg).size * (dValues cfg).size
  if cfg.method != .legacy && nTrials > 1 then
    err := err ++ say o 2 s!"Trying {nTrials} different sets of parameters\n"
  if cfg.method != .legacy && c.trainCount < 5 then
    err := err ++ say o 2 s!"Total number of training samples is {c.trainCount} and is invalid\n" ++ say o 1 "Failed to initialize context\n"
    return failed o err "Src size is incorrect"
  if cfg.percent < 100 && c.trainCount == c.count then
    err := err ++ say o 1 "Total number of testing samples is 0 and is invalid\nFailed to initialize context\n"
    return failed o err "Src size is incorrect"
  let chosen := choose cfg c
  let mismatch := if cfg.method == .fast then "FASTCOVER parameters incorrect\n" else "Cover parameters incorrect\n"
  if chosen.invalid > 0 && o.verbosity >= 2 then
    err := err ++ String.join (List.replicate chosen.invalid mismatch)
  if chosen.k == 0 then return failed o err "Parameter is out of bound"
  if cfg.method == .legacy then
    err := err ++ say o 2 (clear 70 ++ s!"sorting {c.count} files of total size {c.totalSize/1048576} MB ...\n" ++
      "finding patterns ... \n" ++ clear 70 ++ "statistics ... \n")
  else if c.trainSize < cfg.maxSize*10 then
    err := err ++ say o 1 (ratioWarning c.trainSize cfg.maxSize)
  match build c cfg chosen with
  | .error why => return failed o err why
  | .ok dict =>
    if cfg.method == .legacy then
      if dict.noisy then
        err := err ++ say o 2 "warning : pathological dataset : literals are not compressible : samples are noisy or too regular \n"
    else err := err ++ say o 2 (clear 79 ++ reportParams cfg chosen)
    err := err ++ say o 2 s!"Save dictionary of size {dict.bytes.size} into file {outputName o} \n"
    return (⟨0,"",err⟩,some dict.bytes)

end Ztool.Train
