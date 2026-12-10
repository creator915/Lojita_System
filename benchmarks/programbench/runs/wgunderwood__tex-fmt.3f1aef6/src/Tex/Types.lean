import LojitaCtx.Posix.Types
namespace Tex.Types

structure Opts where
  check : Bool := false
  print : Bool := false
  fail : Bool := false
  wrap : Bool := true
  wraplen : Nat := 80
  wrapmin : Nat := 70
  tabsize : Nat := 2
  usetabs : Bool := false
  stdin : Bool := false
  config : Option String := none
  noconfig : Bool := false
  verbosity : String := "warn"
  recursive : Bool := false
  showArgs : Bool := false
  completion : Option String := none
  man : Bool := false
  files : List String := []
  lists : List String := ["itemize", "enumerate", "description", "inlineroman", "inventory"]
  verbatims : List String := ["verbatim", "Verbatim", "lstlisting", "minted", "comment"]
  noIndentEnvs : List String := ["document"]
  wrapChars : List String := [" "]
  seen : List String := []
  deriving Inhabited, Repr

structure FormatFault where
  location : String
  message : String
  deriving Inhabited, Repr

structure Reply where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  fault : Option FormatFault := none
  deriving Inhabited, Repr

structure WrapResult where
  tried : Bool := false
  warn : Bool := false
  pieces : Option (String × String) := none
  fault : Option FormatFault := none
  deriving Inhabited, Repr

abbrev WrapFn := Opts → Nat → String → WrapResult
abbrev ProseCuts := Opts → Nat → String → Option (List String.Slice)

private inductive LogMode | text | esc | interm | csi | osc | stringCtl
  deriving BEq

private def keptCtl (n : Nat) : Bool := n == 9 || n == 10 || n == 12 || n == 13

/-- Strip terminal control sequences from diagnostics only. The formatted
    document itself is never sanitized. -/
def cleanLog (msg : String) : String := Id.run do
  if !(msg.any fun (c : Char) => c.toNat == 127 || (c.toNat < 32 && !keptCtl c.toNat)) then return msg
  let mut mode := LogMode.text
  let mut out := ""
  for c in msg.toList do
    let n := c.toNat
    if n == 27 then mode := .esc
    else if n == 24 || n == 26 then mode := .text
    else if mode == .osc || mode == .stringCtl then
      if mode == .osc && n == 7 then mode := .text
    else if n < 32 then
      if keptCtl n then
        out := out.push c
        mode := .text
    else if n != 127 then
      match mode with
      | .text => out := out.push c
      | .esc =>
        mode := if c == '[' then .csi else if c == ']' then .osc
          else if c == 'P' || c == '^' || c == '_' || c == 'X' then .stringCtl
          else if n < 48 then .interm else .text
      | .interm => if 48 ≤ n && n < 127 then mode := .text
      | .csi => if 64 ≤ n && n < 127 then mode := .text
      | _ => pure ()
  return out

def logEnabled (opts : Opts) (level : String) : Bool :=
  level == "ERROR" || opts.verbosity == "trace" ||
  (opts.verbosity == "info" && level != "TRACE") ||
  (opts.verbosity == "warn" && level == "WARN")

def logLine (opts : Opts) (level path msg : String) : String :=
  if logEnabled opts level then cleanLog (level ++ ": tex-fmt " ++ path ++ ": " ++ msg ++ "\n") else ""

end Tex.Types
