import Scc.Lexicon
import Scc.Types
namespace Scc.Lexer

open Scc.Types
open Scc.Lexicon

-- A block carries both delimiters so nested languages can recognize the opener.
inductive Action where
  | line
  | plain
  | block (op stop : Array UInt8) (nested : Bool)
  | quote (stop : Array UInt8) (escaped doc : Bool)
  | branch
  deriving Inhabited

structure Rule where
  word : Array UInt8
  action : Action
  deriving Inhabited

def rule (w : String) (a : Action) : Rule := ⟨w.toUTF8.data, a⟩

abbrev Rules := Array (List Rule)

def compile (lang : String) (complex : Bool) : Rules :=
  let g := grammar lang
  -- A failed extension of a line marker is consumed as plain text, e.g. "--[x"
  -- in Lua versus its longer "--[[" block opener.
  let stalled := g.blocks.filterMap fun (word,_,_) =>
    match g.lineMarks.find? (fun p => word.startsWith p && word.length > p.length + 1) with
    | none => none
    | some p => some (rule (word.take (p.length + 1)).toString .plain)
  let rs := (g.lineMarks.map fun s => rule s .line) ++
    (g.blocks.map fun (s,t,n) => rule s (.block s.toUTF8.data t.toUTF8.data n)) ++
    (g.docs.map fun (s,t,e) => rule s (.quote t.toUTF8.data e true)) ++
    (g.quotes.map fun (s,t,e) => rule s (.quote t.toUTF8.data e false)) ++
    (if complex then (decisions lang).map (rule · .branch) else []) ++ stalled
  let rs := rs.mergeSort (fun a b => a.word.size ≥ b.word.size)
  rs.foldr (fun r idx => idx.modify ((r.word[0]?.getD 0).toNat) (r :: ·))
    (Array.replicate 256 [])

def atWord (data : Array UInt8) (p : Nat) (word : Array UInt8) : Bool := Id.run do
  if data.size < p + word.size then return false
  for j in [:word.size] do
    if data[p+j]?.getD 0 != word[j]?.getD 0 then return false
  return true

def isSpace (c : UInt8) : Bool := c == 32 || c == 9 || c == 13 || c == 10

inductive Mode where
  | normal
  | rest
  | multi (op stop : Array UInt8) (depth : Nat) (nested : Bool)
  | str (stop : Array UInt8) (allowEscape escaped doc : Bool)
  deriving Inhabited

inductive Kind where
  | white | remark | code
  deriving Inhabited, BEq

def resume : Mode → Mode × Kind
  | .rest | .normal => (.normal, .white)
  | .multi p q d n => (.multi p q d n, .remark)
  | .str q e _ doc => (.str q e false doc, if doc then .remark else .code)

def addLine (c : Counts) : Kind → Counts
  | .white => {c with lines := c.lines + 1, blank := c.blank + 1}
  | .remark => {c with lines := c.lines + 1, comment := c.comment + 1}
  | .code => {c with lines := c.lines + 1, code := c.code + 1}

def lineDetails (mode : Mode) (kind : Kind) : String :=
  let state := match mode with
    | .multi .. => "5" | .str _ _ _ true => "9" | .str .. => "8" | _ => "1"
  let desc := match kind with | .white => "blank" | .remark => "comment" | .code => "code"
  " ended with state: " ++ state ++ ": counted as " ++ desc

structure Observation where
  counts : Counts := {}
  signature : List UInt8 := []
  traceLines : List String := []

def scanDetails (data : Array UInt8) (rules : Rules) (detectBinary keepHash keepTrace : Bool) : Option Observation := Id.run do
  let n := data.size
  let first := if atWord data 0 #[239,187,191] then 3 else 0
  let mut mode := Mode.normal
  let mut kind := Kind.white
  let mut afterDoc := false
  let mut omitFinal := false
  let mut nextByte := first
  let mut c : Counts := {bytes := n}
  let mut sig := []
  let mut trace := []
  for i in [first:n] do
    let b := data[i]?.getD 0
    if b == 10 then
      if keepTrace then trace := lineDetails mode kind :: trace
      c := addLine c kind
      let (next, k) := resume mode
      mode := next
      kind := k
      afterDoc := false
    else if i ≥ nextByte then
      match mode with
      | .rest => pure ()
      | .multi op stop depth nested =>
        if atWord data i stop then
          mode := if depth ≤ 1 then .normal else .multi op stop (depth-1) nested
          nextByte := i + stop.size
        else if nested && atWord data i op then
          mode := .multi op stop (depth+1) nested
          nextByte := i + op.size
      | .str stop allowEscape escaped doc =>
        if escaped then
          mode := .str stop allowEscape false doc
        else if atWord data i stop then
          mode := .normal
          nextByte := i + stop.size
          afterDoc := doc
        else if allowEscape && b == 92 then
          mode := .str stop allowEscape true doc
      | .normal =>
        if !isSpace b then
          if keepHash && kind == .code && i+1 < n then sig := b :: sig
          if afterDoc then kind := .code
          if b == 0 && detectBinary && i < 10000 && i+1 < n && kind == .code then
            return none
          let boundary := i == 0 || isSpace (data[i-1]?.getD 0)
          let rs := rules[b.toNat]?.getD []
          match rs.find? (fun r => (match r.action with | .branch => boundary | _ => true) &&
              atWord data i r.word) with
          | none => kind := .code
          | some r =>
            nextByte := i + r.word.size
            match r.action with
            | .plain => kind := .code
            | .branch =>
              if keepHash then
                for j in [i+1:min (n-1) nextByte] do
                  let cb := data[j]?.getD 0
                  if !isSpace cb then sig := cb :: sig
              c := {c with complexity := c.complexity + 1}
              kind := .code
            | .line =>
              mode := .rest
              if kind != .code then kind := .remark
            | .block op stop nested =>
              mode := .multi op stop 1 nested
              if kind != .code then kind := .remark
            | .quote stop escaped canDoc =>
              if escaped && !canDoc && i != 0 && data[i-1]?.getD 0 == 92 then
                kind := .code
              else
                let doc := canDoc && kind != .code
                if nextByte == n && ((canDoc && r.word[0]?.getD 0 != 114) ||
                    (!escaped && (r.word.size > 1 || kind != .code))) then
                  omitFinal := true
                if !escaped then nextByte := nextByte + 1
                mode := .str stop escaped false doc
                kind := if doc then .remark else .code
  if n > first && data[n-1]?.getD 0 != 10 && !omitFinal then
    if afterDoc && n > nextByte then kind := .code
    if keepTrace then trace := lineDetails mode kind :: trace
    c := addLine c kind
  return some ⟨c,sig,trace.reverse⟩

def scan (data : Array UInt8) (rules : Rules) (detectBinary : Bool) : Option Counts :=
  (scanDetails data rules detectBinary false false).map (·.counts)

end Scc.Lexer

