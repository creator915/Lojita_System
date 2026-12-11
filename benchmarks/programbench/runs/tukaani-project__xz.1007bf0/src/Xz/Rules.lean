import Xz.Types
import Xz.Frame
import Xz.Display
import Xz.Unpack
namespace Xz.Rules
open Xz.Types

def cmd := "/workspace/executable"
def diag (msg : String) := cmd ++ ": " ++ msg ++ "\n"
def label (name : String) (pipe : Bool) := if pipe then "(stdin)" else name
def silent (c : Config) (warning : Bool) : Bool := if warning then c.verbosity < 0 else c.verbosity < -1
def combine (a b : UInt32) : UInt32 := if a == 1 || b == 1 then 1 else max a b
def warningRc (c : Config) : UInt32 := if c.noWarn then 0 else 2
def MiB : Nat := 1048576

def matchSuffix (name suff : String) : Bool :=
  let base := (name.splitOn "/").getLast?.getD name
  !suff.isEmpty && base.length > suff.length && base.endsWith suff

def dest (c : Config) (name : String) : Except String String := do
  let usual := if c.format == "lzma" then ".lzma" else ".xz"
  let tar := if c.format == "lzma" then ".tlz" else ".txz"
  if c.mode == "compress" then
    let opts := if c.format == "raw" then [c.suffix] else [usual,tar,c.suffix]
    if let some s := opts.find? (matchSuffix name) then
      throw s!"File already has '{s}' suffix, skipping"
    return name ++ (if c.suffix.isEmpty then usual else c.suffix)
  else
    let pairs := if c.format == "raw" then [] else
      [(".xz",""),(".txz",".tar"),(".lzma",""),(".tlz",".tar"),(".lz","")]
    let pairs := pairs ++ [(c.suffix,"")]
    let some (s,r) := pairs.find? (fun p => matchSuffix name p.1)
      | throw "Filename has an unknown suffix, skipping"
    return (name.dropEnd s.length).toString ++ r

def rawWarning (c : Config) :=
  if c.format == "raw" && c.filters.isEmpty && c.verbosity >= 0 then
    diag "Using a preset in raw mode is discouraged." ++ diag "The exact options of the presets may vary between software versions."
  else ""

def rawSuffixNeeded (c : Config) := c.mode != "test" && c.mode != "list" && c.format == "raw" && !c.stdout && c.suffix == "" && (c.filesFrom.isSome || c.files.any (· != "-"))
def validate (c : Config) : String :=
  if c.mode == "compress" && (c.format == "xz" || c.format == "auto") && !c.forceSingle && c.blockSize > 0x7fffffffffffffff then diag "Unsupported filter chain or filter options"
  else if rawSuffixNeeded c then diag "With --format=raw, --suffix=.SUF is required unless writing to stdout"
  else if c.mode == "list" && c.format != "auto" && c.format != "xz" then
    diag "--list works only on .xz files (--format=xz or --format=auto)" ++ (if c.format == "lzma" then diag "Try 'lzmainfo' with .lzma files." else "")
  else if c.mode != "list" && c.robot then diag "Compression and decompression with --robot are not supported yet."
  else if c.mode == "compress" && c.format == "lzip" then diag "Compression of lzip files (.lz) is not supported"
  else ""

def dictionaryOverride (c : Config) (n : Nat) : Config :=
  let fs := match c.filters.reverse with
    | [] => []
    | l::rest => ({ l with options := l.options ++ ",dict=" ++ toString n }::rest).reverse
  { c with filters := fs, dictSize := n }

def adjust (c : Config) (ram cores : Nat) : Config × String × Bool := Id.run do
  let comp := c.mode == "compress"
  if c.mode == "list" || (!comp && c.format != "raw") then return (c,"",true)
  let explicit := if comp then c.memComp else c.memDec
  let mt := comp && !c.forceSingle && (c.format == "auto" || c.format == "xz")
  let auto := mt && c.threads == 0 && explicit == 0
  let limit := if auto then ram/4 else explicit
  if limit == 0 then return (c,"",true)
  let hw : Display.Hardware := ⟨ram,cores⟩
  let usage := Display.referenceUsage c hw
  let threads := max 1 usage.threads
  let per := max 1 ((usage.requiredBytes+threads-1)/threads)
  let fits := min threads (limit/per)
  let lim := Unpack.memText limit
  let limM := s!"{(limit+MiB-1)/MiB} MiB"
  if usage.requiredBytes <= limit then return (c,"",true)
  if mt && (fits > 0 || auto) then
    let count := max 1 fits
    let msg := if c.verbosity >= 2 && count != threads then
      diag s!"Reduced the number of threads from {threads} to {count} to not exceed the memory usage limit of {limM}"
      else ""
    return ({c with threads := count},msg,true)
  let err := fun n => if c.verbosity < -1 then "" else
    diag "Memory usage limit is too low for the given filter setup." ++
      diag s!"{(n+MiB-1)/MiB} MiB of memory is required. The limit is {lim}."
  if c.noAdjust || c.format == "raw" then return (c,err per,false)
  let mut msg := if mt && c.verbosity >= 0 then diag s!"Switching to single-threaded mode to not exceed the memory usage limit of {limM}" else ""
  let mut cfg := {c with forceSingle := true, threads := 1}
  let active := (List.range 10).filter fun i =>
    (c.blockList.isEmpty && i == 0) || c.blockList.any (·.1 == i)
  for id in active do
    let current := {(Frame.configured cfg id) with blockList := [], chains := []}
    if (Display.referenceUsage current hw).requiredBytes > limit then
      let d := dictionary current
      let mut changed := false
      let mut required := (Display.referenceUsage current hw).requiredBytes
      for i in [:d/MiB] do
        let n := (d/MiB-i)*MiB
        let fresh := dictionaryOverride current n
        required := (Display.referenceUsage fresh hw).requiredBytes
        if required <= limit then
          if id == 0 then cfg := {cfg with dictSize := n, filters := fresh.filters}
          else cfg := {cfg with chains := (id,fresh.filters)::cfg.chains.filter (·.1 != id)}
          let typ := if c.format == "lzma" then "LZMA1" else "LZMA2"
          let which := if id == 0 then "" else s!" for --filters{id}"
          if c.verbosity >= 0 then msg := msg ++ diag s!"Adjusted {typ} dictionary size{which} from {(d+MiB-1)/MiB} MiB to {n/MiB} MiB to not exceed the memory usage limit of {limM}"
          changed := true
          break
      if !changed then return (cfg,msg++err required,false)
  return (cfg,msg,true)

end Xz.Rules
