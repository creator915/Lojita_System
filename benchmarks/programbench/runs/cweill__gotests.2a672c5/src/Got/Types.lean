import Std
namespace Got.Types

structure Config where
  all : Bool := false
  exported : Bool := false
  onlyPat : String := ""
  exclPat : String := ""
  inputs : Bool := false
  named : Bool := false
  nosub : Bool := false
  par : Bool := false
  write : Bool := false
  cmp : Bool := false
  tmpl : String := ""
  tmplDir : String := ""
  params : String := ""
  paramsFile : String := ""
  ai : Bool := false
  endpoint : String := "http://localhost:11434"
  model : String := "qwen2.5-coder:0.5b"
  minCases : Int := 3
  maxCases : Int := 10
  version : Bool := false
  deriving Inhabited, Repr

structure Result where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  deriving Inhabited, Repr

structure Param where
  name : String := ""
  ty : String := ""
  variadic : Bool := false
  deriving Inhabited, Repr

structure Decl where
  name : String := ""
  fields : List Param := []
  params : List Param := []
  base : String := ""
  isStruct : Bool := false
  deriving Inhabited, Repr

structure Func where
  name : String := ""
  recv : Option Param := none
  params : List Param := []
  args : List Param := []
  results : List Param := []
  body : String := ""
  deriving Inhabited, Repr

structure Source where
  pkg : String := ""
  header : String := ""
  imports : List (String × String) := []
  decls : List Decl := []
  funcs : List Func := []
  deriving Inhabited, Repr

def trim (s : String) := s.trimAscii.toString
def cap (s : String) := s.capitalize

end Got.Types
