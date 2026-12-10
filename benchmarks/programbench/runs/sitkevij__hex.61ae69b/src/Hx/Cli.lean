import Hx.Types
import Hx.CliText
namespace Hx.Cli

open Hx.Types

private structure Opt where
  short : Char
  name : String
  metavar : String
  about : String
  choices : List String := []

private def opts : List Opt := [
  ⟨'c', "cols", "columns", "Set column length", []⟩,
  ⟨'l', "len", "len", "Set <len> bytes to read", []⟩,
  ⟨'f', "format", "format", "Set format of octet: Octal (o), LowerHex (x), UpperHex (X), Binary (b)", ["o", "x", "X", "b"]⟩,
  ⟨'t', "color", "color", "Set color tint terminal output. 0 to disable, 1 to enable", ["0", "1"]⟩,
  ⟨'a', "array", "array_format", "Set source code format output: rust (r), C (c), golang (g), python (p), kotlin (k), java (j), swift (s), fsharp (f)", ["r", "c", "g", "p", "k", "j", "s", "f"]⟩,
  ⟨'u', "func", "func_length", "Set function wave length", []⟩,
  ⟨'p', "places", "func_places", "Set function wave output decimal places", []⟩,
  ⟨'r', "prefix", "prefix", "Include prefix in output (e.g. 0x/0b/0o). 0 to disable, 1 to enable", ["0", "1"]⟩,
  ⟨'h', "help", "", "Print help", []⟩,
  ⟨'V', "version", "", "Print version", []⟩]

private def Opt.flag (o : Opt) := "--" ++ o.name

private def Opt.label (o : Opt) :=
  o.flag ++ (if o.metavar.isEmpty then "" else " <" ++ o.metavar ++ ">")

private def Opt.possible (o : Opt) (sep : String) :=
  if o.choices.isEmpty then "" else sep ++ "[possible values: " ++ String.intercalate ", " o.choices ++ "]"

private def genericUsage (prog : String) := "Usage: " ++ prog ++ " [OPTIONS] [INPUTFILE]"

private def helpLine (o : Opt) :=
  let lhs := "-" ++ String.singleton o.short ++ ", " ++ o.label
  "  " ++ lhs ++ String.ofList (List.replicate (28 - lhs.length) ' ') ++ o.about ++ o.possible " " ++ "\n"

private def helpText (prog : String) :=
  "Futuristic take on hexdump, made in Rust.\n\n\n" ++ genericUsage prog ++
  "\n\nArguments:\n  [INPUTFILE]  Pass file path as an argument, or input data may be passed via stdin\n\nOptions:\n" ++
  String.join (opts.map helpLine)

private structure Seen where
  options : List (Opt × String) := []
  input : Option String := none

private def Seen.findOpt (st : Seen) (key : Char) :=
  st.options.find? fun (o, _) => o.short == key

private def Seen.value (st : Seen) (key : Char) := (st.findOpt key).map Prod.snd

private def smartUsage (prog : String) (st : Seen) (hint : Option Opt := none) : String :=
  let used := st.options.map Prod.fst
  let used := match hint with
    | none => used
    | some o => if (st.findOpt o.short).isSome then used else used ++ [o]
  if used.isEmpty && st.input.isNone then genericUsage prog else
    "Usage: " ++ prog ++ String.join (used.map fun o => " " ++ o.label) ++
      (if st.input.isSome then " <INPUTFILE>" else " [INPUTFILE]")

private def cliError (body : String) : Action :=
  .exit 2 "" ("error: " ++ body ++ "\n\nFor more information, try '--help'.\n")

private def missing (o : Opt) :=
  cliError ("a value is required for '" ++ o.label ++ "' but none was supplied" ++ o.possible "\n  ")

private def accept (prog : String) (st : Seen) (o : Opt) (v : String) : Except Action Seen := do
  if (st.findOpt o.short).isSome then
    throw (cliError ("the argument '" ++ o.label ++ "' cannot be used multiple times\n\n" ++ genericUsage prog))
  if !o.choices.isEmpty && !o.choices.contains v then
    if v.isEmpty then throw (missing o)
    let hint := CliText.closest v o.choices id
    let tip := hint.elim "" fun s => "\n\n  tip: a similar value exists: '" ++ s ++ "'"
    throw (cliError ("invalid value '" ++ CliText.plain v ++ "' for '" ++ o.label ++ "'" ++ o.possible "\n  " ++ tip))
  return { st with options := st.options ++ [(o, v)] }

private def unknown (prog : String) (st : Seen) (flag : String) (isLong : Bool) :=
  let hint := if isLong then CliText.closest (String.ofList (flag.toList.drop 2)) opts Opt.name else none
  let flag := CliText.plain flag
  let tip := match hint with
    | some o => "a similar argument exists: '" ++ o.flag ++ "'"
    | none => "to pass '" ++ flag ++ "' as a value, use '-- " ++ flag ++ "'"
  cliError ("unexpected argument '" ++ flag ++ "' found\n\n  tip: " ++ tip ++ "\n\n" ++ (if isLong then smartUsage prog st hint else genericUsage prog))

private inductive Token where
  | data (s : String)
  | stop
  | opt (o : Opt) (attached : Option String)
  | bad (flag : String) (isLong : Bool)

private def token (s : String) : Token :=
  match s.toList with
  | ['-', '-'] => .stop
  | '-' :: '-' :: cs =>
    let nm := String.ofList (cs.takeWhile (· != '='))
    let v := match cs.dropWhile (· != '=') with
      | [] => none
      | _ :: vs => some (String.ofList vs)
    match opts.find? (·.name == nm) with
    | none => .bad ("--" ++ nm) true
    | some o => .opt o v
  | '-' :: c :: cs =>
    match opts.find? (·.short == c) with
    | none => .bad ("-" ++ String.singleton c) false
    | some o =>
      let v := if o.metavar.isEmpty then none else
        match cs with
        | [] => none
        | '=' :: vs => some (String.ofList vs)
        | vs => some (String.ofList vs)
      .opt o v
  | _ => .data s

private inductive Pending where
  | clear
  | option (o : Opt) (v : Option String)
  | file (s : String)

private def commit (prog : String) (st : Seen) : Pending → Except Action Seen
  | .clear => .ok st
  | .file p => .ok {st with input := some p}
  | .option o none => .error (missing o)
  | .option o (some v) => accept prog st o v

-- For a mistyped long flag, form usage from the options seen up to that
-- position, even if validation of the preceding separate value is pending.
private def diagnosticState (st : Seen) : Pending → Seen
  | .file p => {st with input := some p}
  | .option o (some v) =>
    let opts := if (st.findOpt o.short).isSome then
      st.options.filter (fun (prev, _) => prev.short != o.short)
    else st.options ++ [(o,v)]
    {st with options := opts}
  | _ => st

private def scan (prog : String) (st : Seen) (pending : Pending) (literal : Bool) :
    List String → Except Action Seen
  | [] => commit prog st pending
  | arg :: rest => do
    match (if literal then Token.data arg else token arg) with
    | .bad flag l => throw (unknown prog (diagnosticState st pending) flag l)
    | .stop => scan prog st pending true rest
    | .data v =>
      if !literal then
        if let .option o none := pending then
          return ← scan prog st (.option o (some v)) false rest
      let pendingFile := match pending with | .file _ => true | _ => false
      if pendingFile || st.input.isSome then
        throw (cliError ("unexpected argument '" ++ CliText.plain v ++ "' found\n\n" ++ genericUsage prog))
      let st' ← commit prog st pending
      scan prog st' (.file v) literal rest
    | .opt o v =>
      if o.metavar.isEmpty then
        if let some x := v then
          throw (cliError ("unexpected value '" ++ CliText.plain x ++ "' for '" ++ o.flag ++ "' found; no more were expected\n\n" ++
            smartUsage prog st (some o)))
      let st' ← commit prog st pending
      if o.metavar.isEmpty then
        throw (.exit 0 (if o.short == 'h' then helpText prog else "hx 0.7.0\n") "")
      match v with
      | none => scan prog st' (.option o none) false rest
      | some x =>
        let st'' ← accept prog st' o x
        scan prog st'' .clear false rest

private inductive IntError where
  | empty | digit | overflow

private def uintDigits (acc : Nat) : List Char → Except IntError Nat
  | [] => .ok acc
  | c :: cs =>
    if c < '0' || c > '9' then .error .digit else
      let v := 10 * acc + (c.toNat - '0'.toNat)
      if v > 18446744073709551615 then .error .overflow else uintDigits v cs

private def uint (s : String) : Except IntError Nat :=
  match s.toList with
  | [] => .error .empty
  | ['+'] => .error .digit
  | '+' :: ds => uintDigits 0 ds
  | ds => uintDigits 0 ds

private def intError (o : Opt) (e : IntError) : Action :=
  let (kind, desc) := match e with
    | .empty => ("Empty", "cannot parse integer from empty string")
    | .digit => ("InvalidDigit", "invalid digit found in string")
    | .overflow => ("PosOverflow", "number too large to fit in target type")
  .exit 1 "" ("-" ++ String.singleton o.short ++ ", " ++ o.flag ++ " <integer> expected. ParseIntError { kind: " ++ kind ++
    " }\nerror: " ++ desc ++ "\n")

private def number (st : Seen) (key : Char) (dflt : Nat) : Except Action Nat :=
  match st.findOpt key with
  | none => .ok dflt
  | some (o, v) =>
    match uint v with
    | .ok n => .ok n
    | .error e => .error (intError o e)

private def config (st : Seen) : Except Action Config := do
  let cfg : Config := {
    fmt := (st.value 'f').getD "x"
    color := (st.value 't').map (· == "1")
    arrayFmt := st.value 'a'
    prefixOn := st.value 'r' != some "0"
  }
  if (st.value 'u').isSome then
    let p ← number st 'p' cfg.places
    let n ← number st 'u' 0
    return { cfg with func := some n, places := p }
  let c ← number st 'c' cfg.cols
  let l ← number st 'l' cfg.len
  return { cfg with cols := c, len := l, input := st.input }

/-- Parse once, also reporting any file open which must precede a runtime numeric error. -/
def parseWithInput (prog : String) (args : List String) : Action × Option String :=
  match scan (CliText.plain prog) {} .clear false args with
  | .error a => (a, none)
  | .ok st =>
    match config st with
    | .ok cfg => (.run cfg, none)
    | .error a => (a, if (st.value 'u').isSome then none else st.input)

/-- Parse arguments excluding argv[0]. The program basename only affects usage text. -/
def parse (prog : String) (args : List String) : Action :=
  (parseWithInput prog args).1

/-- On a cols/len conversion failure, which input (if any) should be opened first? -/
def inputBeforeError (args : List String) : Option String :=
  (parseWithInput "" args).2

end Hx.Cli
