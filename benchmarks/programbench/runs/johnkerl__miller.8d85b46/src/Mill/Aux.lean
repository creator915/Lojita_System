import Mill.Types
import Mill.Help
import Mill.Cli
import Mill.Dsl
import Mill.Json
namespace Mill.Aux
open Mill.Types Mill.Cli

def replUsage := "Usage: executable repl [options] {zero or more data-file names}\n-v Prints the expressions's AST (abstract syntax tree), which gives\n   full transparency on the precedence and associativity rules of\n   Miller's grammar, to stdout.\n\n-d Like -v but uses a parenthesized-expression format for the AST.\n\n-D Like -d but with output all on one line.\n\n-w Show warnings about uninitialized variables\n\n-q Don't show startup banner\n\n-s Don't show prompts\n\n--load {DSL script file} Load script file before presenting the prompt.\n   If the name following --load is a directory, load all \"*.mlr\" files\n   in that directory.\n\n--mload {DSL script files} -- Like --load but works with more than one filename,\n   e.g. '--mload *.mlr --'.\n\n-h|--help Show this message.\n\nOr any --icsv, --ojson, etc. reader/writer options as for the main Miller command line.\n\nAny data-file names are opened just as if you had waited and typed :open {filenames}\nat the Miller REPL prompt.\n"
def replHelp := "Options:\n:help intro\n:help examples\n:help repl-list\n:help repl-details\n:help prompt\n:help function-names\n:help function-details\n:help find {substring}, e.g. :help find gmt or :help find map. Shorthand: ??map\n:help {name}, e.g. :help sec2gmt. Shorthand: ?sec2gmt\n"

def makePlan (args : List String) : Option (Except Result Plan) := Id.run do
  let verb := args.headD ""
  let rest := args.drop 1
  if verb == "aux-list" then return some (.error (status (Mill.Help.page "aux-list")))
  if !["lecat","hex","unhex","termcvt","repl"].contains verb then return none
  let flags := rest.takeWhile (·.startsWith "-")
  let opts := flags.map (·,"")
  let usage := if verb == "repl" then replUsage else Mill.Help.page (verb ++ " -h")
  if flags.contains "-h" || flags.contains "--help" then return some (.error (status usage))
  if verb == "termcvt" && !flags.any (·.contains "2") then return some (.error (fail usage))
  for k in flags do
    if (verb == "lecat" && k != "--mono") || (verb == "hex" && k != "-r") then
      return some (.error (fail ("mlr " ++ verb ++ ": unrecognized option " ++ Mill.Help.quote k ++ ".\n")))
  return some (.ok {input := {name := "aux",opts},cmds := [{name := verb,opts}],files := rest.drop flags.length})

def hexDigits (n size : Nat) : String :=
  String.ofList (((List.range size).reverse).map fun j => Mill.Json.hexDigit (n/16^j%16))
def hex (raw : Bool) (s : String) : String := Id.run do
  let chars := s.toList.toArray
  let mut out := ""
  for i in [0:chars.size:16] do
    if !raw then out := out ++ hexDigits i 8 ++ ": "
    let mut ascii := ""
    for j in [:16] do
      if j > 0 && j%4 == 0 then out := out ++ " "
      if let some x := chars[i+j]? then
        out := out ++ hexDigits x.toNat 2 ++ " "
        ascii := ascii.push (if x >= ' ' && x <= '~' then x else '.')
      else out := out ++ "   "
    if !raw then out := out ++ "|" ++ ascii ++ "|"
    out := out ++ "\n"
  return out
def unhex (s : String) : Result := Id.run do
  let mut out := ""
  for l in (s.splitOn "\n").dropLast do
    for w in ((l.replace "\t" " ").splitOn " ") do
      if w.trimAscii.isEmpty then continue
      let some n := readInt ("0x" ++ w.trimAscii.toString) | return fail "mlr unhex: expected integer\n"
      out := out.push (Char.ofNat (n.toNat%256))
  return status out
def repl (s : String) : Result := Id.run do
  let mut env : Mill.Dsl.Env := {}
  let mut out := ""
  for line in s.splitOn "\n" do
    let line := line.trimAscii.toString
    if [":q",":quit",":exit"].contains line then break
    if line.startsWith ":help" || line == "?" then
      out := out ++ replHelp
      continue
    if line.startsWith ":" then continue
    let ts := Mill.Dsl.lex line
    let root := Mill.Dsl.parse (ts.length+128) ts "block"
    let (v,m) := Mill.Dsl.ev 512 env root
    for r in m.out.reverse do
      out := out ++ (r.get "").s
    env := {m with out := []}
    if !v.missing then out := out ++ (if ["map","array"].contains v.k then Mill.Json.render v true else v.s) ++ "\n"
  return {out,err := env.err}
def run (c : Cmd) (s : String) : Result :=
  match c.name with
  | "hex" => status (hex (c.has "-r") s)
  | "unhex" => unhex s
  | "termcvt" =>
    let pat := (c.opts.find? (·.1.contains "2")).getD ("","")
    let sep := fun (x : String) => if x == "crlf" then "\r\n" else if x == "cr" then "\r" else "\n"
    let parts := (pat.1.drop 2).toString.splitOn "2"
    status (s.replace (sep (parts.headD "")) (sep (parts.getLast?.getD "")))
  | "lecat" =>
    let mono := c.has "--mono"
    let t := s.replace "\r" (if mono then "[CR]" else "\x1b[31;01m[CR]\x1b[0m")
    status (t.replace "\n" (if mono then "[LF]\n" else "\x1b[32;01m[LF]\n\x1b[0m"))
  | _ => repl s
end Mill.Aux
