import LojitaCtx.Posix.Types
namespace Css.Types

abbrev Decls := List (String × String)
abbrev Targets := List (String × Nat)

structure Options where
  mini : Bool := false
  recover : Bool := false
  bundle : Bool := false
  browsers : Bool := false
  targets : Targets := []
  query : String := ""
  custom : Bool := false
  sourcemap : Bool := false
  modules : Bool := false
  dashed : Bool := false
  pattern : String := "[hash]_[local]"
  modPath : String := ""
  files : List String := []
  out : String := ""
  dir : String := ""
  filename : String := "stdin"
  deriving Inhabited, Repr

structure Response where
  stdout : String := ""
  stderr : String := ""
  status : Nat := 0
  deriving Inhabited, Repr

def trim (s : String) := s.trimAscii.toString
def sp (o : Options) := if o.mini then "" else " "
def comma (o : Options) := "," ++ sp o
def unquote (s : String) :=
  if (s.startsWith "\"" && s.endsWith "\"") || (s.startsWith "'" && s.endsWith "'") then
    ((s.drop 1).dropEnd 1).toString
  else s
def json (s : String) :=
  "\"" ++ ((((((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n").replace "\r" "\\r").replace "\t" "\\t").replace "\x0c" "\\f" ++ "\"")

def panicMsg (loc msg : String) : Response :=
  { status := 134, stderr := "\nthread 'main' (pid) panicked at src/main.rs:" ++ loc ++ ":\n" ++ msg ++
     "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" }

def unwrapMsg (loc msg : String) :=
  panicMsg loc ("called `Result::unwrap()` on an `Err` value: " ++ msg)

def isOld (o : Options) (browser : String) (major : Nat) :=
  o.targets.any fun (b, v) => b == browser && v < major

def lowerNesting (o : Options) :=
  o.targets.any fun (b,v) => v < match b with
    | "chrome" | "edge" | "android" => 120
    | "firefox" => 117
    | "ios_saf" | "safari" => 18
    | "opera" => 106
    | _ => 999

end Css.Types
