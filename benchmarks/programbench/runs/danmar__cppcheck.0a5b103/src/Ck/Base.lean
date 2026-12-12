import Std
namespace Ck.Base

def clean (s : String) : String := s.trimAscii.toString
def skip (s : String) (n : Nat) : String := (s.drop n).toString
def before (s sep : String) : String := (s.splitOn sep).headD ""
def after (s sep : String) : String := String.intercalate sep (s.splitOn sep).tail
def slash (s : String) : String := s.replace "\\" "/"

def dir (s : String) : String :=
  let t := slash s
  (t.dropEnd ((t.splitOn "/").getLast?.getD "").length).toString

def normalize (s : String) : String := Id.run do
  let mut ss := []
  for w in (slash s).splitOn "/" do
    if w == "" || w == "." then continue
    if w == ".." && !ss.isEmpty && ss.head? != some ".." then
      ss := ss.tail
    else ss := w :: ss
  let body := String.intercalate "/" ss.reverse
  return if s.startsWith "/" then "/" ++ body else if body.isEmpty && !s.isEmpty then "." else body

def joinPath (d s : String) : String :=
  if d.isEmpty || s.startsWith "/" then normalize s
  else normalize (d ++ "/" ++ s)

abbrev Files := List (String × String)

def lookup (fs : Files) (s : String) : Option String :=
  fs.lookup (normalize s)

structure Opts where
  args : List (String × String) := []
  enabled : List String := ["error"]
  paths : List String := []
  deriving Inhabited

-- Each option occurrence, including repeated -D, -I, etc., in command-line order.
def Opts.values (o : Opts) (key : String) : List String :=
  (o.args.filter (·.1 == key)).map Prod.snd

def Opts.val (o : Opts) (key : String) (d : String := "") : String :=
  ((o.values key).getLast?).getD d

def Opts.has (o : Opts) (key : String) : Bool := o.args.any (·.1 == key)
def Opts.isOn (o : Opts) (name : String) : Bool := o.enabled.contains name

structure Tok where
  s : String
  line : Nat
  col : Nat
  file : String := ""
  deriving Inhabited, Repr

structure Diag where
  id : String
  msg : String
  file : String
  line : Nat
  col : Nat
  severity : String := "error"
  verbose : String := ""
  cwe : Nat := 0
  symbol : String := ""
  file0 : String := ""
  related : List (Tok × String) := []
  deriving Inhabited, Repr

structure Config where
  label : String := ""
  tokens : List Tok := []
  output : String := ""
  deriving Inhabited

structure Preprocessed where
  configs : List Config := []
  diags : List Diag := []
  deriving Inhabited

structure Project where
  paths : List String := []
  options : List (String × String) := []
  notices : String := ""
  deriving Inhabited, Repr

end Ck.Base
