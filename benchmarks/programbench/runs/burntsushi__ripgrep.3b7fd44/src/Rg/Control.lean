import LojitaCtx.Posix.Types
import Rg.Types
import Rg.Runtime
import Rg.Help
import Rg.Completions
import Rg.Man
namespace Rg.Control
open Rg.Types Rg.Runtime LojitaCtx.Posix

def output (s : String) (c : UInt32 := 0) : Reply := {stdout := b s, code := c}

def special (o : Opts) : Option Reply :=
  match o.pick ["help","version","pcre2-version"] with
  | some ("help",v) => some <| output (if v == "short" then Help.shortHelp else Help.longHelp)
  | some ("version",v) => some <| output (if v == "short" then Help.shortVersion else Help.longVersion)
  | some _ => some <| output "PCRE2 is not available in this build of ripgrep.\n" 1
  | none => none

def modes : List String := ["files","type-list","generate","count","count-matches","files-with-matches","files-without-match","json"]
def effectiveMode (o : Opts) := o.opts.reverse.foldl (fun acc (k,_) =>
  if modes.contains k then k else if k == "no-json" && acc == "json" then "" else acc) ""
def generator (o : Opts) : Reply :=
  output <| match o.get "generate" with
    | "man" => Man.man
    | "complete-bash" => Completions.completebash
    | "complete-zsh" => Completions.completezsh
    | "complete-fish" => Completions.completefish
    | "complete-powershell" => Completions.completepowershell
    | _ => ""

def boolOpt (o : Opts) (key : String) (enabled : Bool) := o.put (if enabled then key else "no-" ++ key)

def normalize (ctx : Context) (o : Opts) : Opts := Id.run do
  let mode := effectiveMode o
  let mut p : Opts := ⟨o.opts.flatMap fun kv =>
    if kv.1 == "pretty" then [("color","always"), ("heading",""), ("line-number",""),kv]
    else if (modes.contains kv.1 && mode != kv.1) || kv.1 == "no-json" then []
    else [kv]⟩
  let isVim := p.on "vimgrep"
  let cols := p.on "column" isVim
  let nums := p.on "line-number" (cols || isVim || ctx.tty || mode == "json")
  let heading := p.on "heading" ctx.tty && !isVim
  let c := p.get "color" "auto"
  let useColor := c == "always" || c == "ansi" ||
    (c == "auto" && ctx.tty && (!isVim || p.has "color") && ctx.var "TERM" != "dumb" && ctx.var "NO_COLOR" == "")
  if ctx.tty then p := p.put "stdout-tty"
  p := boolOpt p "column" cols
  p := boolOpt p "line-number" nums
  p := boolOpt p "heading" heading
  return ((p.put "color" (if useColor then "always" else "never")).put "working-dir" ctx.cwd).put "host-name" (ctx.var "HOSTNAME")

structure Query where
  opts : Opts
  mode : String
  sources : List Src
  roots : List String
  implicitDot : Bool
  given : List String := []
  configArgsUsed : List String := []
  deriving Inhabited

def prepare (ctx : Context) (o : Opts) (args : List String) : Except String Query := do
  let mode := effectiveMode o
  let search := !(["files","type-list","generate"].contains mode)
  let mut ps := o.opts.reverse.filter (fun kv => kv.1 == "file" || kv.1 == "regexp")
  let mut paths := args
  if search && ps.isEmpty then
    let x :: xs := args | throw "rg: ripgrep requires at least one pattern to execute a search\n"
    ps := [("regexp",x)]
    paths := xs
  let usedIn := search && ps.contains ("file", "-")
  if usedIn && paths.contains "-" then
    throw "rg: error: attempted to read patterns from stdin while also searching stdin\n"
  let stdIn := paths.isEmpty && search && !usedIn && ctx.stdinReadable
  let dot := paths.isEmpty && !stdIn
  let roots := if paths.isEmpty then [if stdIn then "-" else "."] else paths
  return {opts := normalize ctx o, mode, sources := if search then ps else [], roots, implicitDot := dot, given := paths}

def engine (o : Opts) : String :=
  match o.pick ["engine","pcre2","no-pcre2","auto-hybrid-regex","no-auto-hybrid-regex"] with
  | some ("engine",v) => v
  | some ("pcre2",_) => "pcre2"
  | some ("auto-hybrid-regex",_) => "auto"
  | _ => "default"
def compileFinder (compile : Opts → List String → Except String Finder) (o : Opts) (ps : List String) : Except String Finder :=
  if engine o == "pcre2" then .error "rg: PCRE2 is not available in this build of ripgrep\n"
  else match compile o ps with
    | .error e =>
      if engine o != "auto" then .error e
      else
        let sep := "~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~\n"
        .error ("rg: regex could not be compiled with either the default regex engine or with PCRE2.\n\ndefault regex engine error:\n" ++
          sep ++ (e.dropPrefix "rg: ").toString ++ sep ++ "\nPCRE2 regex engine error:\nPCRE2 is not available in this build of ripgrep\n")
    | .ok f => .ok f

def showFilename (q : Query) (w : Walked) : Bool :=
  match q.opts.last ["with-filename","no-filename"] with
  | "no-filename" => false
  | "with-filename" => true
  | _ => w.sawDir || q.roots.length != 1 || q.opts.on "vimgrep"

def hexByte (a c : Char) : Option UInt8 := do
  let val := fun (ch : Char) =>
    if ch >= '0' && ch <= '9' then some (ch.toNat - 48)
    else if ch.toLower >= 'a' && ch.toLower <= 'f' then some (ch.toLower.toNat - 87)
    else none
  let hi ← val a
  let lo ← val c
  return UInt8.ofNat (hi*16+lo)

def unescChars : List Char → Bytes
  | '\\'::'x'::a::c::cs => match hexByte a c with
    | some v => v :: unescChars cs
    | none => b (String.ofList ['\\','x',a,c]) ++ unescChars cs
  | '\\'::c::cs => (match c with
    | 'r' => [13] | 'n' => [10] | 't' => [9] | 'a' => [7] | 'v' => [11] | 'f' => [12] | '\\' => [92]
    | _ => b (String.ofList ['\\',c])) ++ unescChars cs
  | c::cs => b (String.singleton c) ++ unescChars cs
  | [] => []
def unescape (s : String) := unescChars s.toList

def pathName (q : Query) (p : String) : String :=
  if p == "-" then "<stdin>"
  else if let some s := q.opts.get? "path-separator" then
    if s == "" then p else p.replace "/" (str (unescape s))
  else p

def groupSeparator (q : Query) : Bytes :=
  let o := q.opts
  if !q.mode.isEmpty || o.on "quiet" then [] else
  if o.on "heading" then [10] else
  if o.last ["passthru","no-passthru","after-context","before-context","context"] == "passthru" then [] else
  if (o.num "before-context" (o.num "context") != 0 || o.num "after-context" (o.num "context") != 0) &&
       o.on "context-separator" true then unescape (o.get "context-separator" "--") ++ [10]
  else []

end Rg.Control
