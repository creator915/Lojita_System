import Dupl.Types
namespace Dupl.Cli

structure Options where
  files : Bool := false
  html : Bool := false
  plumbing : Bool := false
  vendor : Bool := false
  verbose : Bool := false
  threshold : Int := 15
  paths : List String := []
  deriving Inhabited, Repr

def usage : String := "Usage: dupl [flags] [paths]\n\nPaths:\n  If the given path is a file, dupl will use it regardless of\n  the file extension. If it is a directory, it will recursively\n  search for *.go files in that directory.\n\n  If no path is given, dupl will recursively search for *.go\n  files in the current directory.\n\nFlags:\n  -files\n    \tread file names from stdin one at each line\n  -html\n    \toutput the results as HTML, including duplicate code fragments\n  -plumbing\n    \tplumbing (easy-to-parse) output for consumption by scripts or tools\n  -t, -threshold size\n    \tminimum token sequence size as a clone (default 15)\n  -vendor\n    \tcheck files in vendor directory\n  -v, -verbose\n    \texplain what is being done\n\nExamples:\n  dupl -t 100\n    \tSearch clones in the current directory of size at least\n    \t100 tokens.\n  dupl $(find app/ -name '*_test.go')\n    \tSearch for clones in tests in the app directory.\n  find app/ -name '*_test.go' |dupl -files\n    \tThe same as above.\n"

def boolArg : String → Option Bool
  | "1" | "t" | "T" | "TRUE" | "true" | "True" => some true
  | "0" | "f" | "F" | "FALSE" | "false" | "False" => some false
  | _ => none

def digit (c : Char) : Nat :=
  let i := c.toNat
  if i >= 48 && i <= 57 then i-48
  else if i >= 65 && i <= 70 then i-55
  else if i >= 97 && i <= 102 then i-87
  else 16

def parseInt (s : String) : Except String Int := do
  let (neg, raw) := match s.toList with
    | '-'::r => (true,r) | '+'::r => (false,r) | r => (false,r)
  let (base, ds, prefixed) := match raw with
    | '0' :: ('x' :: rest) | '0' :: ('X' :: rest) => (16,rest,true)
    | '0' :: ('o' :: rest) | '0' :: ('O' :: rest) => (8,rest,true)
    | '0' :: ('b' :: rest) | '0' :: ('B' :: rest) => (2,rest,true)
    | '0' :: rest => (8,'0'::rest,false)
    | rest => (10,rest,false)
  if ds.isEmpty then throw "parse error"
  let mut n := 0
  let mut allowSep := prefixed
  let mut hasDigit := false
  for c in ds do
    if c == '_' then
      if !allowSep then throw "parse error"
      allowSep := false
    else
      let d := digit c
      if d >= base then throw "parse error"
      allowSep := true
      hasDigit := true
      n := base*n+d
      if n > 18446744073709551615 then throw "value out of range"
  if !allowSep || !hasDigit then throw "parse error"
  if n > (if neg then 9223372036854775808 else 9223372036854775807) then throw "value out of range"
  return if neg then -(Int.ofNat n) else Int.ofNat n

def quoteFlag (s : String) : String :=
  let hex := "0123456789abcdef".toList
  "\"" ++ String.join (s.toList.map fun c =>
    match c with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\t' => "\\t"
    | c => let n := c.toNat
           if n == 7 then "\\a" else if n == 8 then "\\b" else if n == 11 then "\\v"
           else if n == 12 then "\\f" else if n < 32 || n == 127 then
             "\\x" ++ String.ofList [hex[n/16]!, hex[n%16]!]
           else String.singleton c) ++ "\""

def setThreshold (o : Options) (k v : String) : Except String Options :=
  match parseInt v with
  | .error e => .error ("invalid value " ++ quoteFlag v ++ " for flag -" ++ k ++ ": " ++ e ++ "\n")
  | .ok n => .ok {o with threshold := n}

def parseAux (o : Options) : List String → Except String Options
  | [] => .ok o
  | a :: args => do
    if a == "--" then return {o with paths := args}
    if a == "-" || !a.startsWith "-" then return {o with paths := a :: args}
    let flag := (a.drop (if a.startsWith "--" then 2 else 1)).toString
    if flag.startsWith "-" || flag.startsWith "=" then throw ("bad flag syntax: " ++ a ++ "\n")
    let parts := flag.splitOn "="
    let name := parts.headD ""
    let hasVal := !parts.tail.isEmpty
    let value := String.intercalate "=" parts.tail
    match name with
    | "h" | "help" => throw ""
    | "t" | "threshold" =>
      if hasVal then parseAux (← setThreshold o name value) args
      else match args with
        | [] => throw ("flag needs an argument: -" ++ name ++ "\n")
        | v :: rest => parseAux (← setThreshold o name v) rest
    | "files" | "html" | "plumbing" | "vendor" | "verbose" | "v" =>
      let some b := (if hasVal then boolArg value else some true)
        | throw ("invalid boolean value " ++ quoteFlag value ++ " for -" ++ name ++ ": parse error\n")
      let o' := match name with
        | "files" => {o with files := b}
        | "html" => {o with html := b}
        | "plumbing" => {o with plumbing := b}
        | "vendor" => {o with vendor := b}
        | _ => {o with verbose := b}
      parseAux o' args
    | _ => throw ("flag provided but not defined: -" ++ name ++ "\n")

def parse (args : List String) := parseAux {} args

end Dupl.Cli
