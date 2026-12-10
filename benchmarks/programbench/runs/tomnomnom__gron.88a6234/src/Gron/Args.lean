import Gron.Types
namespace Gron.Args
open Gron.Types

def usage : String := "Transform JSON (from a file, URL, or stdin) into discrete assignments to make it greppable\n\nUsage:\n  gron [OPTIONS] [FILE|URL|-]\n\nOptions:\n  -u, --ungron     Reverse the operation (turn assignments back into JSON)\n  -v, --values     Print just the values of provided assignments\n  -c, --colorize   Colorize output (default on tty)\n  -m, --monochrome Monochrome (don't colorize output)\n  -s, --stream     Treat each line of input as a separate JSON object\n  -k, --insecure   Disable certificate validation\n  -x, --proxy      Set proxy configuration\n      --noproxy    Comma-separated list of hosts for which not to use a proxy, if one is specified.\n  -j, --json       Represent gron data as JSON stream\n      --no-sort    Don't sort output (faster)\n      --version    Print version information\n\nExit Codes:\n  0\tOK\n  1\tFailed to open file\n  2\tFailed to read input\n  3\tFailed to form statements\n  4\tFailed to fetch URL\n  5\tFailed to parse statements\n  6\tFailed to encode JSON\n\nExamples:\n  gron /tmp/apiresponse.json\n  gron http://jsonplaceholder.typicode.com/users/1 \n  curl -s http://jsonplaceholder.typicode.com/users/1 | gron\n  gron http://jsonplaceholder.typicode.com/users/1 | grep company | gron --ungron\n"

structure Config where
  opts : Opts := {}
  monochrome : Bool := false
  version : Bool := false
  proxy : String := ""
  noProxy : String := ""
  insecure : Bool := false
  source : String := ""
  deriving Inhabited

private def boolVal : String → Option Bool
  | "1" | "t" | "T" | "true" | "TRUE" | "True" => some true
  | "0" | "f" | "F" | "false" | "FALSE" | "False" => some false
  | _ => none

private def setBit (c : Config) (name : String) (v : Bool) : Option Config :=
  match name with
  | "u" | "ungron" => some { c with opts.ungron := v }
  | "v" | "values" => some { c with opts.values := v }
  | "c" | "colorize" => some { c with opts.color := v }
  | "m" | "monochrome" => some { c with monochrome := v }
  | "s" | "stream" => some { c with opts.stream := v }
  | "k" | "insecure" => some { c with insecure := v }
  | "j" | "json" => some { c with opts.json := v }
  | "no-sort" => some { c with opts.noSort := v }
  | "version" => some { c with version := v }
  | _ => none

private def failFlag (msg : String) : Result ⊕ Config :=
  .inl { err := msg ++ "\n" ++ usage, code := 2 }

private def setText (c : Config) (name val : String) : Config :=
  if name == "noproxy" then {c with noProxy := val} else {c with proxy := val}

private def finish (tty : Bool) (c : Config) (src : String) : Result ⊕ Config :=
  if c.version then .inl { out := "gron version dev\n" }
  else .inr {c with source := src, opts.color := c.opts.color || (tty && !c.monochrome)}

private def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48+n else 87+n)

private def hex4 (n : Nat) : String :=
  String.ofList [(hexDigit (n / 4096 % 16)), (hexDigit (n / 256 % 16)),
    (hexDigit (n / 16 % 16)), (hexDigit (n % 16))]

private def quoteFlag (v : String) : String :=
  let escaped := v.toList.map fun ch => match ch.toNat with
    | 7 => "\\a" | 8 => "\\b" | 9 => "\\t" | 10 => "\\n" | 11 => "\\v"
    | 12 => "\\f" | 13 => "\\r" | 34 => "\\\"" | 92 => "\\\\"
    | n =>
      if n < 32 || n == 127 then ("\\x".push (hexDigit (n/16))).push (hexDigit (n%16))
      else if (128 <= n && n <= 160) || n == 173 || n == 0x1680 || n == 0x180e ||
          (0x2000 <= n && n <= 0x200f) || (0x2028 <= n && n <= 0x202f) ||
          (0x205f <= n && n <= 0x206f) || n == 0x3000 || n == 0xfeff then "\\u" ++ hex4 n
      else String.singleton ch
  "\"" ++ String.join escaped ++ "\""

def parse (tty : Bool) (c : Config) : List String → Result ⊕ Config
  | [] => finish tty c ""
  | arg :: more =>
    if !arg.startsWith "-" || arg == "-" then finish tty c arg
    else if arg == "--" then finish tty c (more.headD "")
    else
      let body := ((arg.drop (if arg.startsWith "--" then 2 else 1))).toString
      if body.startsWith "-" || body.startsWith "=" then failFlag ("bad flag syntax: " ++ arg)
      else
        let parts := body.splitOn "="
        let flag := parts.headD ""
        let val := parts.tail
        let param := String.intercalate "=" val
        if flag == "h" || flag == "help" then .inl { err := usage }
        else if flag == "x" || flag == "proxy" || flag == "noproxy" then
          if val.isEmpty then match more with
            | [] => failFlag ("flag needs an argument: -" ++ flag)
            | next :: tail => parse tty (setText c flag next) tail
          else parse tty (setText c flag param) more
        else
          match setBit c flag ((boolVal param).getD true) with
          | none => failFlag ("flag provided but not defined: -" ++ flag)
          | some cfg =>
            if !val.isEmpty && (boolVal param).isNone then
              failFlag ("invalid boolean value " ++ quoteFlag param ++ " for -" ++ flag ++ ": parse error")
            else parse tty cfg more

end Gron.Args
