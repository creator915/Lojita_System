import Eth.Request
namespace Eth.Help

inductive Page where
  | root | enc | dec | encFun | encParams | decFun | decLog | decParams
  deriving DecidableEq, Inhabited

def Page.command : Page → String
  | .root => "executable"
  | .enc => "executable encode"
  | .dec => "executable decode"
  | .encFun => "executable encode function"
  | .encParams => "executable encode params"
  | .decFun => "executable decode function"
  | .decLog => "executable decode log"
  | .decParams => "executable decode params"

def Page.version (p : Page) : String :=
  let name := if p == .root then "ethabi-cli" else p.command.replace " " "-"
  name ++ " 18.0.0"

def Page.about : Page → String
  | .root => "Ethereum ABI coder"
  | .enc => "Encode ABI call"
  | .dec => "Decode ABI call result"
  | .encFun | .decFun => "Load function from JSON ABI file"
  | .encParams | .decParams => "Specify types of input params inline"
  | .decLog => "Decode event log"

def Page.children : Page → List (String × Page)
  | .root => [("decode", .dec), ("encode", .enc)]
  | .enc => [("function", .encFun), ("params", .encParams)]
  | .dec => [("function", .decFun), ("log", .decLog), ("params", .decParams)]
  | _ => []

def Page.isGroup (p : Page) : Bool := !p.children.isEmpty

def Page.required : Page → List String
  | .encFun => ["<abi-path>", "<function-name-or-signature>"]
  | .decFun => ["<abi-path>", "<function-name-or-signature>", "<data>"]
  | .decParams => ["<data>"]
  | .decLog => ["<abi-path>", "<event-name-or-signature>", "<data>"]
  | _ => []

def Page.hasLenient : Page → Bool
  | .encFun | .encParams => true
  | _ => false

inductive ValOpt | pair | param | ty | topic
  deriving DecidableEq, Inhabited

def Page.opt : Page → Option ValOpt
  | .encFun => some .param
  | .encParams => some .pair
  | .decParams => some .ty
  | .decLog => some .topic
  | _ => none

def ValOpt.key : ValOpt → Char
  | .pair => 'v'
  | .param => 'p'
  | .ty => 't'
  | .topic => 'l'

def ValOpt.display : ValOpt → String
  | .pair => "-v <type-or-param> <type-or-param>"
  | .param => "-p <params>..."
  | .ty => "-t <type>..."
  | .topic => "-l <topic>..."

def Page.usage (p : Page) (used : List String := []) : String :=
  let rest :=
    if p.isGroup && used.isEmpty then ["<SUBCOMMAND>"]
    else if used.isEmpty then
      (if p.hasLenient then ["[FLAGS]"] else []) ++
      (if p.opt.isSome then ["[OPTIONS]"] else []) ++ p.required
    else
      let key := fun (s : String) =>
        if s.startsWith "--" then (s.drop 2).toString else (s.drop 3).toString.dropWhile (· == '<') |>.toString
      p.required ++ used.mergeSort (fun a b => key a ≤ key b)
  String.intercalate " " (p.command :: rest)

private def helpAbout := "Prints this message or the help of the given subcommand(s)"

private def subcommands (p : Page) : String :=
  let entries := p.children.map fun (key, page) => (key, page.about)
  let rows := (entries ++ [("help", helpAbout)]).mergeSort (fun a b => a.1 ≤ b.1)
  let width := rows.foldl (fun n r => max n r.1.length) 0
  "\nSUBCOMMANDS:\n" ++ String.join (rows.map fun (key, desc) =>
    "    " ++ key ++ String.ofList (List.replicate (width - key.length + 4) ' ') ++ desc ++ "\n")

private def arguments (p : Page) : String :=
  if p.required.isEmpty then ""
  else
    let width := p.required.foldl (fun n arg => max n arg.length) 0
    "\nARGS:\n" ++ String.join (p.required.map fun arg =>
      "    " ++ arg ++ String.ofList (List.replicate (width - arg.length + 4) ' ') ++ "\n")

private def flagLines (p : Page) : String :=
  let lenient := if p.hasLenient then
    "    -l, --lenient    Allow short representation of input params" ++
      (if p == .encParams then " (numbers are in decimal form)" else "") ++ "\n"
    else ""
  "FLAGS:\n    -h, --help       Prints help information\n" ++ lenient ++
    "    -V, --version    Prints version information\n"

private def longParamsBody :=
  "FLAGS:\n    -h, --help       \n            Prints help information\n\n" ++
  "    -l, --lenient    \n            Allow short representation of input params (numbers are in decimal form)\n\n" ++
  "    -V, --version    \n            Prints version information\n\n\n" ++
  "OPTIONS:\n    -v <type-or-param> <type-or-param>        \n" ++
  "            Pairs of types directly followed by params in the form:\n" ++
  "            \n            -v <type1> <param1> -v <type2> <param2> ...\n"

def text (p : Page) (longForm : Bool) : String :=
  let header := p.version ++ "\n" ++ p.about ++ "\n\nUSAGE:\n    " ++ p.usage ++ "\n\n"
  if p == .encParams && longForm then header ++ longParamsBody
  else
    let options := match p.opt with
      | none => ""
      | some k =>
        "\nOPTIONS:\n    " ++ k.display ++ "        " ++
        (if k == .pair then "Pairs of types directly followed by params in the form:" else "") ++ "\n"
    header ++ flagLines p ++ options ++ arguments p ++
      (if p.isGroup then subcommands p else "")

end Eth.Help
