import LojitaCtx.Posix.Types
namespace Chrom.Types

structure Tok where
  kind : String
  val : String
  deriving Inhabited, Repr, BEq

def mergeTokens (ts : List Tok) : List Tok := (ts.foldl (fun acc t =>
    if t.val.isEmpty then acc else
    match acc with
    | x :: xs => if x.kind == t.kind then {x with val := x.val ++ t.val} :: xs else t :: acc
    | [] => [t]) []).reverse

structure Opts where
  lexer : String := "autodetect"
  style : String := "swapoff"
  formatter : String := "terminal"
  filename : String := ""
  files : List String := []
  flags : List String := []
  values : List (String × String) := []
  styleXML : String := ""
  deriving Inhabited, Repr

def Opts.has (o : Opts) (key : String) : Bool := o.flags.contains key
def Opts.get (o : Opts) (key dflt : String) : String :=
  (o.values.lookup key).getD dflt

end Chrom.Types
