import LojitaCtx.Posix.Types
namespace Aln.Core
open LojitaCtx.Posix

abbrev Strs := List String

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def str (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD ""
def drop (s : String) (n : Nat) := (s.drop n).toString
def take (s : String) (n : Nat) := (s.take n).toString
def trim (s : String) := s.trimAscii.toString
def nat (s : String) := s.toNat?.getD 0
def int (s : String) := s.toInt?.getD 0
def lines (s : String) : Strs :=
  let ls := s.splitOn "\n"
  (if ls.getLast? == some "" then ls.dropLast else ls).map fun l =>
    if l.endsWith "\r" then (l.dropEnd 1).toString else l
def unlines (ls : Strs) : String := if ls.isEmpty then "" else String.intercalate "\n" ls ++ "\n"
def tabs := String.intercalate "\t"
def bit (v mask : Nat) := v &&& mask != 0
def pad (n : Nat) (s : String) (c := '0') := String.ofList (List.replicate (n-s.length) c) ++ s
def frac (numer denom prec : Nat) : String :=
  let scale := 10 ^ prec
  let q := numer * scale / denom
  let rem := numer * scale % denom * 2
  let n := if rem > denom || (rem == denom && q%2 == 1) then q+1 else q
  toString (n / scale) ++ if prec == 0 then "" else "." ++ pad prec (toString (n % scale))
def digit (c : Char) := if c.isDigit then c.toNat - 48 else if c.isAlpha then c.toLower.toNat - 87 else 99
def parseNum (s : String) : Option Nat := Id.run do
  let (base, ds) := if s.toLower.startsWith "0x" then (16,drop s 2) else if s.startsWith "0" then (8,s) else (10,s)
  if ds.isEmpty || ds.toList.any (fun c => digit c >= base) then return none
  return some (ds.toList.foldl (fun a c => a * base + digit c) 0)
def flagNames : Strs := ["PAIRED","PROPER_PAIR","UNMAP","MUNMAP","REVERSE","MREVERSE","READ1","READ2","SECONDARY","QCFAIL","DUP","SUPPLEMENTARY"]
def flag? (s : String) : Option Nat := do
  if let some v := parseNum s then return v
  let mut v := 0
  for f in s.toUpper.splitOn "," do
    let i := flagNames.idxOf f
    if i == flagNames.length then none else v := v ||| (1 <<< i)
  return v

structure Opts where
  pos : Strs := []
  opts : List (String × String) := []
  missing : String := ""
  deriving Inhabited

def Opts.has (o : Opts) (k : String) : Bool := o.opts.any (·.1 == k)
def Opts.get (o : Opts) (k : String) (d := "") : String := (o.opts.reverse.lookup k).getD d
def Opts.all (o : Opts) (k : String) : Strs := (o.opts.filter (·.1 == k)).map Prod.snd
def Opts.num (o : Opts) (k : String) (d := 0) : Nat := ((o.get k).toNat?).getD d
def Opts.file (o : Opts) := o.pos.headD "-"

-- Option names are stored without dashes, in original order.
def parse (args : Strs) (takesArg : String) (longArgs : Strs := []) (aliases : List (String × String) := []) : Opts := Id.run do
  let mut o : Opts := {}
  let mut stop := false
  for a in args do
    if o.missing != "" then
      o := { o with opts := (o.missing,a)::o.opts, missing := "" }
    else if stop || a == "-" || !a.startsWith "-" then
      o := { o with pos := a::o.pos }
    else if a == "--" then stop := true
    else if a.startsWith "--" then
      let ps := (drop a 2).splitOn "="
      let name := ps.headD ""
      let k := (aliases.lookup name).getD name
      if ps.length == 1 && (longArgs.contains name || (k.length == 1 && takesArg.contains k)) then
        o := { o with missing := k }
      else o := { o with opts := (k,String.intercalate "=" (ps.drop 1))::o.opts }
    else
      let mut rest := drop a 1
      for c in rest.toList do
        rest := drop rest 1
        let k := String.singleton c
        if takesArg.contains c && rest == "" then o := { o with missing := k }; break
        o := { o with opts := (k,if takesArg.contains c then rest else "")::o.opts }
        if takesArg.contains c then break
  return { o with pos := o.pos.reverse, opts := o.opts.reverse }

structure Ctx where
  cmd : String
  args : Strs
  files : List (String × Bytes) := []
  cwd : String := "/work"
  deriving Inhabited

def Ctx.raw (c : Ctx) (p : String) := c.files.lookup p
def Ctx.exists (c : Ctx) (p : String) := (c.raw p).isSome
def Ctx.read (c : Ctx) (p : String) := str ((c.raw p).getD [])
def Ctx.cl (c : Ctx) := String.intercalate " " ("/workspace/executable" :: c.cmd :: c.args)

structure Resp where
  out : String := ""
  err : String := ""
  code : Nat := 0
  files : List (String × Bytes) := []
  deriving Inhabited

def fail (err : String) (code := 1) : Resp := {err, code}
def Resp.put (r : Resp) (p s : String) : Resp :=
  if p == "-" || p == "" then {r with out := r.out ++ s}
  else {r with files := r.files ++ [(p,bytes s)]}

def field (xs : Strs) (pre : String) (d := "") :=
  match xs.find? (·.startsWith pre) with
  | none => d
  | some x => drop x pre.length

def cigarOps (s : String) : List (Nat × Char) := Id.run do
  let mut ops := []
  let mut n := 0
  for ch in s.toList do
    if ch.isDigit then n := n*10 + digit ch
    else
      ops := (n,ch)::ops
      n := 0
  return ops.reverse

def cigarLen (s : String) (ops : String := "MDN=X") :=
  (cigarOps s).foldl (fun n op => if ops.contains op.2 then n+op.1 else n) 0

structure Rec where
  name : String := "*"
  flag : Nat := 0
  ref : String := "*"
  pos : Nat := 0
  mq : Nat := 0
  cigar : String := "*"
  mate : String := "*"
  mpos : Nat := 0
  tlen : Int := 0
  seq : String := "*"
  qual : String := "*"
  tags : Strs := []
  deriving Inhabited, Repr

def Rec.has (r : Rec) (mask : Nat) := bit r.flag mask
def Rec.len (r : Rec) := if r.seq == "*" then 0 else r.seq.length
def Rec.last (r : Rec) := r.pos + max 1 (cigarLen r.cigar) - 1
def Rec.tag (r : Rec) (k : String) (d := "") :=
  match r.tags.find? (·.startsWith (k ++ ":")) with
  | none => d
  | some t => drop t 5
def Rec.line (r : Rec) :=
  tabs ([r.name,toString r.flag,r.ref,toString r.pos,toString r.mq,r.cigar,r.mate,
    toString r.mpos,toString r.tlen,r.seq,r.qual] ++ r.tags)

structure Sam where
  header : Strs := []
  refs : List (String × Nat) := []
  reads : List Rec := []
  warn : String := ""
  bad : Nat := 0
  deriving Inhabited, Repr

def refsOf (header : Strs) := (header.filter (·.startsWith "@SQ\t")).map fun h =>
  let fs := h.splitOn "\t"
  (field fs "SN:", nat (field fs "LN:"))

-- Like getopt, keep the order within each class, but put the option
-- words and all their arguments before the remaining positional words.
def Ctx.permuted (c : Ctx) (pos : Strs) : Ctx := Id.run do
  let mut rest := pos
  let mut opts := []
  for a in c.args do
    if rest.head? == some a then rest := rest.drop 1
    else opts := a :: opts
  if !rest.isEmpty then return c
  return {c with args := opts.reverse ++ pos}

def pg (c : Ctx) (h : Strs) : Strs := Id.run do
  let pgs := (h.filter (·.startsWith "@PG\t")).map (·.splitOn "\t")
  let ids := pgs.map (field · "ID:")
  let prev := pgs.map (field · "PP:")
  let ends := (pgs.filter (fun tags => (field tags "PP:") != "" && !prev.contains (field tags "ID:"))).map (field · "ID:")
  let parents := if ends.isEmpty then [ids.getLast?.getD ""] else ends
  let idx := if ids.isEmpty then h.length else h.length - (h.reverse.takeWhile (!·.startsWith "@PG\t")).length
  let mut names := ids
  let mut n := 0
  let mut result := h.take idx
  for parent in parents do
    let mut id := "samtools"
    if names.contains id then
      for _ in [0:names.length+1] do
        n := n+1
        id := "samtools." ++ toString n
        if !names.contains id then break
    names := id::names
    result := result ++ ["@PG\tID:" ++ id ++ "\tPN:samtools" ++
      (if parent == "" then "" else "\tPP:" ++ parent) ++ "\tVN:5855b7e\tCL:" ++ c.cl]
  return result ++ h.drop idx

def revComp (s : String) : String := String.ofList (s.toList.reverse.map fun c =>
  match ("=ACMGRSVTWYHKDBN".toList.idxOf c.toUpper) with
  | i => "=TGKCYSBAWRDMHVN".toList[i]?.getD c)

def openErr (p : String) := "[E::hts_open_format] Failed to open file \"" ++ p ++ "\" : No such file or directory\n"

end Aln.Core
