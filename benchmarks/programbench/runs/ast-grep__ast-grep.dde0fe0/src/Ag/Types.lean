import Std
import Ag.Yaml
namespace Ag.Types

structure Opts where
  cmd : String := "run"
  paths : List String := []
  kv : List (String × String) := []
  deriving Inhabited, Repr

def Opts.values (o : Opts) (k : String) : List String :=
  (o.kv.filter (fun p => p.1 == k)).map Prod.snd
def Opts.get? (o : Opts) (k : String) := (o.values k).getLast?
def Opts.get (o : Opts) (k : String) (d := "") := (o.get? k).getD d
def Opts.has (o : Opts) (k : String) := (o.get? k).isSome

structure Span where
  lo : Nat := 0
  hi : Nat := 0
  deriving Inhabited, Repr, BEq

def slice (s : String) (r : Span) : String :=
  (String.fromUTF8? (s.toUTF8.extract r.lo r.hi)).getD ""

structure Mark where
  span : Span
  style : String
  message : Option String := none
  deriving Inhabited, Repr

structure Hit where
  span : Span
  single : List (String × Span) := []
  multi : List (String × List Span) := []
  transformed : List (String × String) := []
  replacement : Option String := none
  ruleId : Option String := none
  severity : String := "hint"
  message : String := ""
  note : Option String := none
  secondary : List Span := []
  metadata : List (String × String) := []
  matchedPart : Option Span := none
  explicitEdit : Option Span := none
  metadataValue : Option Ag.Yaml.Val := none
  marks : Option (List Mark) := none
  deriving Inhabited

def Hit.editSpan (h : Hit) : Span := h.explicitEdit.getD (if h.ruleId.isSome then h.span else h.matchedPart.getD h.span)

def Hit.highlights (h : Hit) : List Mark :=
  let sec := if h.secondary.isEmpty then (h.multi.lookup "secondary").getD [] else h.secondary
  h.marks.getD (⟨h.span,"primary",none⟩ :: sec.map (fun s => ⟨s,"secondary",none⟩))

def Hit.primaryMarks (h : Hit) : List Mark :=
  (h.highlights.filter (·.style == "primary")).mergeSort (fun a b => a.span.lo ≤ b.span.lo)

structure Doc where
  path : String
  src : String
  lang : String := ""
  deriving Inhabited, Repr

structure Found where
  doc : Doc
  hits : List Hit
  deriving Inhabited

structure Reply where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  writes : List (String × String) := []
  dirs : List String := []
  deriving Inhabited, Repr

end Ag.Types
