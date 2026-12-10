import Argc.Types
namespace Argc.BuildParam
open Argc.Types

abbrev Lines := List String

def pad (xs : Lines) : Lines := xs.map ("    " ++ ·)

def dq (s : String) : String := "\"" ++ s ++ "\""

-- A shell word for data, distinct from an intentionally emitted variable reference.
def word (s : String) : String :=
  if s.isEmpty || s.toList.any (fun c => " \t\n\\\"'#$%&()*;<=>?[`|~".contains c) then
    "'" ++ s.replace "'" "'\\''" ++ "'"
  else s

def words (xs : List String) : String := String.intercalate " " (xs.map word)

def defaultExpr (v : String) : String :=
  if v.startsWith "`" && v.endsWith "`" && v.length >= 2 then
    dq ("$(" ++ ((v.drop 1).dropEnd 1).toString ++ ")")
  else word v

def varName (p : Param) : String := "argc_" ++ sanitize p.id
def valueRef (v : String) : String := dq ("${" ++ v ++ ":-}")
def isEmptyTest (v : String) : String := "[[ -z " ++ valueRef v ++ " ]]"
def hasValueTest (v : String) : String := "[[ -n " ++ valueRef v ++ " ]]"
def brackets (s : String) (required : Bool) : String :=
  if required then "<" ++ s ++ ">" else "[" ++ s ++ "]"

def notationChars : Bool → List Char → List Char
  | _, [] => []
  | prevLower, c :: cs =>
    let rest := notationChars c.isLower cs
    if c == '_' then '-' :: rest
    else if prevLower && c.isUpper then '-' :: c :: rest
    else c.toUpper :: rest

def implicitNotation (p : Param) : String :=
  let raw := if p.longName.startsWith "+" then (p.id.dropPrefix "plus_").toString else p.id
  String.ofList (notationChars false raw.toList)

def notationOrName (p : Param) : String :=
  p.notations.head?.getD (implicitNotation p)

def optNotations (p : Param) : List String := Id.run do
  let ns := if p.notations.isEmpty then [implicitNotation p] else p.notations
  if p.terminated then
    let last := ns.getLast?.getD ""
    if !last.endsWith "~" then return ns.dropLast ++ [last ++ "~"]
  return ns

def optionDisplay (p : Param) : String :=
  if p.kind == .flag then p.longName else
    let ns := optNotations p
    let values := match ns with
      | [n] => if p.multi then brackets n p.required ++ "..." else brackets n true
      | _ => String.intercalate " " (ns.map (brackets · true))
    p.longName ++ (if p.assigned then "=" else " ") ++ values

def posMulti (p : Param) : Bool := p.multi || p.terminated || !p.delim.isEmpty

def posDisplay (p : Param) : String :=
  brackets (notationOrName p) p.required ++ (if posMulti p then "..." else "")

def choiceList (p : Param) : Option String :=
  if !p.choices.isEmpty then some (dq ("$(printf \"%s\\n\" " ++ words p.choices ++ ")"))
  else if !p.choiceFn.isEmpty && p.validateFn then some (dq ("$(" ++ p.choiceFn ++ ")"))
  else none

def validate (p : Param) (label value : String) : Lines :=
  (choiceList p).toList.map fun cs =>
    "_argc_validate_choices '" ++ label ++ "' " ++ cs ++ " " ++ value

def optNames (p : Param) : List String :=
  [p.longName, p.shortName].filter (!·.isEmpty)

def signChars (c : Cmd) : String :=
  if c.opts.any (fun p => (optNames p).any (·.startsWith "+")) then "-+" else "-"

def errDuplicate (p : Param) : String :=
  "_argc_die \"error: the argument \\`" ++ p.longName ++ "\\` cannot be used multiple times\""

def nextIndex := "_argc_index=$((_argc_index + 1))"

def flagArm (p : Param) : Lines :=
  let v := varName p
  ["if [[ \"$_argc_item\" == *=* ]]; then",
   "    _argc_die \"error: flag \\`" ++ p.longName ++ "\\` don't accept any value\"",
   "fi", nextIndex, "if " ++ hasValueTest v ++ "; then",
   "    " ++ (if p.multi then v ++ "=$((" ++ v ++ " + 1))" else errDuplicate p),
   "else", "    " ++ v ++ "=1", "fi"]

def takeValues (p : Param) (signs : String) : Lines :=
  let (mn, mx) := ({ p with notations := optNotations p } : Param).numArgs
  let display := optionDisplay p
  let takeLine := String.intercalate " " ["_argc_take_args", dq display, toString mn, toString mx,
    dq (if p.terminated then "" else signs), dq p.delim]
  if p.assigned then
    ["if [[ \"$_argc_key\" == \"$_argc_item\" ]]; then"] ++
    pad (if mn == 0 then ["_argc_take_args_values=()", "_argc_take_args_len=0"]
         else ["_argc_die \"error: incorrect number of values for \\`" ++ display ++ "\\`\""]) ++
    ["else", "    " ++ takeLine, "fi"]
  else [takeLine]

def optionArm (p : Param) (signs : String) : Lines :=
  let v := varName p
  let n := (optNotations p).head?.getD ""
  takeValues p signs ++ ["_argc_index=$((_argc_index + _argc_take_args_len + 1))"] ++
    validate p ("`<" ++ n ++ ">`") "\"${_argc_take_args_values[@]}\"" ++
    (if p.isArray then [v ++ "+=(\"${_argc_take_args_values[@]}\")"] else
     ["if " ++ isEmptyTest v ++ "; then", "    " ++ v ++ "=\"${_argc_take_args_values[0]:-}\"",
      "else", "    " ++ errDuplicate p, "fi"])

def caseArm (names : List String) (lines : Lines) : Lines :=
  [String.intercalate " | " names ++ ")"] ++ pad (lines ++ [";;"])

def optionCase (p : Param) (signs : String) : Lines :=
  if p.kind == .flag && (p.id == "help" || p.id == "version") then []
  else caseArm (optNames p) (if p.kind == .flag then flagArm p else optionArm p signs)

def envName (p : Param) : String :=
  if p.bindEnv == "$$" then (sanitize p.id).toUpper else (p.bindEnv.dropPrefix "$").toString

def bindValues (p : Param) (display : String) (array : Bool) : Lines :=
  let e := envName p
  let split := if p.delim.isEmpty then "_argc_env_values=(" ++ dq ("$" ++ e) ++ ")" else
    "IFS=" ++ dq p.delim ++ " read -r -a _argc_env_values <<<" ++ dq ("$" ++ e)
  [split] ++ validate p ("environment variable `" ++ e ++ "` that bound to `" ++ display ++ "`")
      "\"${_argc_env_values[@]}\"" ++
    [varName p ++ (if array then "=(\"${_argc_env_values[@]}\")" else "=\"${_argc_env_values[0]}\"")]

def bindOption (p : Param) : Lines :=
  if p.bindEnv.isEmpty then [] else
    let v := varName p
    let e := envName p
    let test := "if " ++ isEmptyTest v ++ " && " ++ hasValueTest e ++ "; then"
    if p.kind == .flag then
      [test, "    if _argc_check_bool " ++ e ++ " " ++ dq p.longName ++ "; then",
       "        " ++ v ++ "=1", "    fi", "fi"]
    else [test ++ "        "] ++ pad (bindValues p (optionDisplay p) p.isArray) ++ ["fi"]

def defaultOption (p : Param) : Lines :=
  match p.defaultVal with
  | none => []
  | some d => ["if " ++ isEmptyTest (varName p) ++ "; then",
               "    " ++ varName p ++ "=" ++ defaultExpr d, "fi"]

def requiredOptions (ps : List Param) (reset : Bool) : Lines :=
  let reqs := (ps.filter (·.required)).map fun p => varName p ++ ":" ++ optionDisplay p
  if reqs.isEmpty then []
  else ["_argc_required_flag_options" ++ (if reset then "=(" else "+=(") ++ words reqs ++ ")"]

def posAssign (p : Param) : Lines :=
  if !p.delim.isEmpty then
    ["_argc_split_positionals \"$values_index\" \"$values_size\" " ++ dq p.delim,
     varName p ++ "=(\"${_argc_split_positionals_values[@]}\")"]
  else if posMulti p then [varName p ++ "=(\"${argc__positionals[@]:values_index:values_size}\")"]
  else [varName p ++ "=\"${argc__positionals[values_index]}\""]

def positional (p : Param) (idx : Nat) : Lines :=
  let v := varName p
  let label := posDisplay p
  let value := if posMulti p then dq ("${" ++ v ++ "[@]}") else dq ("$" ++ v)
  ["IFS=: read -r values_index values_size <<<\"${_argc_match_positionals_values[" ++ toString idx ++ "]:-}\"",
   "if [[ -n \"$values_index\" ]]; then"] ++
  pad (posAssign p ++ validate p ("`" ++ label ++ "`") value) ++
  (if p.bindEnv.isEmpty then [] else
     ["elif " ++ hasValueTest (envName p) ++ "; then            "] ++
     pad (bindValues p label (posMulti p) ++ ["argc__positionals+=(\"${_argc_env_values[@]}\")"])) ++
  (match p.defaultVal with
   | some d => ["else", "    " ++ v ++ "=" ++ defaultExpr d,
                "    argc__positionals+=(" ++ dq ("$" ++ v) ++ ")"]
   | none => if p.required then
       ["else", "    _argc_die \"error: the required environments \\`" ++ label ++ "\\` were not provided\""]
     else []) ++
  ["fi"]

def positionals (ps : List Param) : Lines :=
  if ps.isEmpty then [] else
    ["_argc_match_positionals " ++ String.intercalate " " (ps.map fun p => if posMulti p then "1" else "0"),
     "local values_index values_size"] ++
    ps.zipIdx.flatMap (fun (p, i) => positional p i)

def environment (p : Param) : Lines :=
  let v := p.id
  let check := validate p ("environment variable `" ++ v ++ "`") (dq ("$" ++ v))
  match p.defaultVal with
  | some d =>
    ["if " ++ isEmptyTest v ++ "; then", "    export " ++ v ++ "=" ++ defaultExpr d] ++
    (if check.isEmpty then [] else ["else"] ++ pad check) ++ ["fi"]
  | none => if check.isEmpty then [] else
    ["if " ++ hasValueTest v ++ "; then"] ++ pad check ++ ["fi"]

def environments (ps : List Param) : Lines :=
  let reqs := (ps.filter (·.required)).map (fun p => p.id ++ ":" ++ p.id)
  (if reqs.isEmpty then [] else ["_argc_required_envs=(" ++ words reqs ++ ")"]) ++
    ps.flatMap environment

end Argc.BuildParam
