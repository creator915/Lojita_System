import LojitaCtx.Posix.Types
namespace Rhit.Types

structure Hit where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  ip : String
  method : String
  path : String
  status : String
  bytes : Nat
  referer : String
  raw : String
  deriving Inhabited, Repr

def pad2 (n : Nat) : String := (if n < 10 then "0" else "") ++ toString n
def Hit.date (h : Hit) : String := toString h.year ++ "/" ++ pad2 h.month ++ "/" ++ pad2 h.day
def Hit.time (h : Hit) : String := pad2 h.hour ++ ":" ++ pad2 h.minute ++ ":" ++ pad2 h.second

structure Config where
  files : List String := []
  color : String := "auto"
  key : String := "hits"
  length : Nat := 1
  fields : List String := ["date","status","ref","path"]
  changes : Bool := false
  all : Bool := false
  noNameCheck : Bool := false
  silent : Bool := false
  output : String := "tables"
  dateFilter : Option String := none
  timeFilter : Option String := none
  statusFilter : Option String := none
  pathFilter : Option String := none
  methodFilter : Option String := none
  ipFilter : Option String := none
  refFilter : Option String := none
  width : Nat := 50
  colored : Bool := false
  deriving Inhabited, Repr

def rustQuote (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c => match c with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\t' => "\\t"
    | '\r' => "\\r"
    | x => String.singleton x) ++ "\""

end Rhit.Types
