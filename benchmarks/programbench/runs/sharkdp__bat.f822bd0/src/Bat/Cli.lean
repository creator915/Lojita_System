import Bat.Types
import Bat.Catalog
namespace Bat.Cli
open Bat.Types Bat.Catalog

structure Reply where
  code : UInt32 := 0
  out : String := ""
  err : String := ""
  deriving Inhabited

abbrev Result := Except Reply
def batError (s : String) : Reply := { code := 1, err := "\x1b[31m[bat error]\x1b[0m: " ++ s ++ "\n" }
def warn (s : String) := "\x1b[33m[bat warning]\x1b[0m: " ++ s ++ "\n"
def bad (s : String) : Reply := { code := 2, err := "error: " ++ s ++ "\n" }

def short : List (Char × String) :=
  [('A',"show-all"), ('p',"plain"), ('l',"language"), ('H',"highlight-line"),
   ('d',"diff"), ('S',"chop-long-lines"), ('n',"number"), ('f',"force-colorization"),
   ('P',"no-paging"), ('m',"map-syntax"), ('s',"squeeze-blank"), ('r',"line-range"),
   ('L',"list-languages"), ('u',"unbuffered"), ('E',"quiet-empty"),
   ('V',"version"), ('h',"help")]

def params : Options :=
  [("nonprintable-notation","notation"), ("binary","behavior"), ("language","language"),
   ("fallback-syntax","fallback-syntax"), ("highlight-line","N:M"), ("file-name","name"),
   ("diff-context","N"), ("tabs","T"), ("wrap","mode"), ("terminal-width","width"),
   ("color","when"), ("italic-text","when"), ("decorations","when"), ("paging","when"),
   ("pager","command"), ("map-syntax","glob:syntax"), ("ignored-suffix","ignored-suffix"),
   ("theme","theme"), ("theme-light","theme"), ("theme-dark","theme"),
   ("squeeze-limit","squeeze-limit"), ("strip-ansi","when"), ("style","components"),
   ("line-range","N:M"), ("completion","SHELL")]

def flags := short.map Prod.snd ++ params.map Prod.fst ++
  ["list-themes","diagnostic","acknowledgements","set-terminal-title","config-file",
   "config-dir","cache-dir","generate-config-file","no-config","no-custom-assets","no-pager"]

def label (k : String) : String :=
  "--" ++ k ++ (match params.lookup k with
    | some s => " <" ++ s ++ ">"
    | none => if k == "plain" then "..." else "")

def values : String → List String
  | "color" | "decorations" | "paging" => ["auto","never","always"]
  | "wrap" => ["auto","never","character","word"]
  | "italic-text" => ["always","never"]
  | "binary" => ["no-printing","as-text"]
  | "nonprintable-notation" => ["unicode","caret"]
  | "strip-ansi" => ["auto","always","never"]
  | "completion" => ["bash","fish","ps1","zsh"]
  | _ => []

def possible (k : String) : String :=
  if (values k).isEmpty then "" else "\n  [possible values: " ++ String.intercalate ", " (values k) ++ "]"

def withoutSign (s : String) := if s.startsWith "+" || s.startsWith "-" then (s.drop 1).toString else s
def unsigned? (s : String) := (if s.startsWith "+" then (s.drop 1).toString else s).toNat?.filter (· ≤ 18446744073709551615)
def defaultStyles := ["changes","grid","header-filename","numbers","snip"]
def allStyles := defaultStyles ++ ["rule","header-filesize"]
def validStyles := allStyles ++ ["default","plain","auto","header","full"]

-- Jaro-Winkler, in thousandths, for option and value suggestions.
def similarity (a b : String) : Nat := Id.run do
  let x := a.toList.toArray
  let y := b.toList.toArray
  if x.isEmpty || y.isEmpty then return 0
  let rad := (max x.size y.size) / 2 - 1
  let mut marks := Array.replicate y.size false
  let mut matched := #[]
  let mut lead := 0
  for i in [:x.size] do
    if i == lead && i < 4 && x[i]? == y[i]? then lead := lead + 1
    for j in [i-rad:min y.size (i+rad+1)] do
      if !marks[j]! && x[i]! == y[j]! then
        marks := marks.set! j true
        matched := matched.push x[i]!
        break
  let m := matched.size
  if m == 0 then return 0
  let mut swaps := 0
  let mut n := 0
  for j in [:y.size] do
    if marks[j]! then
      if matched[n]! != y[j]! then swaps := swaps + 1
      n := n + 1
  let r := (1000*m/x.size + 1000*m/y.size + 1000*(m-swaps/2)/m)/3
  return if r > 700 then r + lead * (1000-r)/10 else r

def suggest (s : String) (choices : List String) : String :=
  if s.length > 128 then "" else
  (choices.foldl (fun (r : String × Nat) k =>
    let n := similarity s k
    if n >= r.2 then (k,n) else r) ("",700)).1

def validate (k v : String) : Result Unit := do
  let pre := "invalid value '" ++ v ++ "' for '" ++ label k ++ "'"
  if !(values k).isEmpty && !(values k).contains v then
    let close := suggest v (values k)
    throw (bad (pre ++ possible k ++ if close.isEmpty then "" else "\n\n  tip: a similar value exists: '" ++ close ++ "'"))
  if k == "style" then
    for s in v.splitOn "," do
      let name := withoutSign s
      unless validStyles.contains name do throw (bad (pre ++ ": Unknown style '" ++ name ++ "'"))
  if ["tabs","diff-context","squeeze-limit"].contains k && (unsigned? v).isNone then
    throw (bad (pre ++ if k == "squeeze-limit" then ": Requires a non-negative number" else ": must be a number"))
  if k == "terminal-width" then
    if (withoutSign v).toNat?.isNone then throw (bad (pre ++ ": must be an offset or number"))
    if v.toNat? == some 0 then throw (bad (pre ++ ": terminal width cannot be zero"))

structure Args where
  opts : Options := []
  files : List String := []
  literal : Bool := false
  pending : String := ""
  deriving Inhabited

def usage (a : Args) (extra : String := "") : String :=
  let ks := ((a.opts.map Prod.fst ++ [extra]).filter (fun s =>
    s != "" && !["config-dir","config-file","no-config","cache-dir","generate-config-file","no-custom-assets","no-pager","no-paging"].contains s)).eraseDups
  let args := if a.files.isEmpty then " [FILE]..." else " <FILE>..."
  if ks.isEmpty && !a.files.isEmpty then "\n\nUsage: executable" ++ args
  else if ks.isEmpty then "\n\nUsage: executable [OPTIONS]" ++ args ++ "\n       executable <COMMAND>"
  else "\n\nUsage: executable " ++ String.intercalate " " (ks.map label) ++ args

def unknown (a : Args) (s : String) : Reply :=
  let guess := if s.startsWith "--" then suggest (s.drop 2).toString flags else ""
  let msg := "unexpected argument '" ++ s ++ "' found\n\n  tip: "
  if guess != "" then bad (msg ++ "a similar argument exists: '--" ++ guess ++ "'" ++ usage a guess)
  else bad (msg ++ "to pass '" ++ s ++ "' as a value, use '-- " ++ s ++ "'" ++ usage a)

def add (a : Args) (k v : String) : Result Args := do
  validate k v
  let os := a.opts.filter fun p =>
    !((p.1 == "plain" && k == "number") || (p.1 == "number" && k == "plain"))
  return { a with opts := os ++ [(k,v)], pending := "" }

def missing (k : String) := bad ("a value is required for '" ++ label k ++ "' but none was supplied" ++ possible k)

def one (a : Args) (k : String) (value : Option String) (longForm : Bool) : Result Args := do
  if has params k then
    if let some v := value then add a k v else return { a with pending := k }
  else
    if let some v := value then
      throw (bad ("unexpected value '" ++ v ++ "' for '" ++ label k ++ "' found; no more were expected" ++ usage a k))
    if k == "version" then throw { out := version }
    if k == "help" then throw { out := if longForm then longHelp else shortHelp }
    add a k ""

def cluster (a : Args) : List Char → Result Args
  | [] => .ok a
  | c :: rest => do
    let some k := short.lookup c | throw (unknown a ("-" ++ String.singleton c))
    if has params k && !rest.isEmpty then
      one a k (some (String.ofList (if rest.head? == some '=' then rest.drop 1 else rest))) false
    else
      let b ← one a k none false
      cluster b rest

def longKey (s : String) :=
  match s with
  | "fallback-language" => "fallback-syntax"
  | "no-pager" => "no-paging"
  | _ => s

def step (a : Args) (s : String) : Result Args := do
  let isFlag := s.startsWith "-" && s != "-"
  if a.pending != "" then
    if !isFlag || ["line-range","terminal-width"].contains a.pending then return ← add a a.pending s
    if (s.toList[1]?).any Char.isDigit then throw (unknown a (s.take 2).toString)
    throw (missing a.pending)
  if a.literal || !isFlag then return { a with files := a.files ++ [s] }
  if s == "--" then return { a with literal := true }
  if s.startsWith "--" then
    let parts := (s.drop 2).toString.splitOn "="
    let k := longKey (parts.headD "")
    unless flags.contains k do throw (unknown a ("--" ++ k))
    one a k (if parts.length < 2 then none else some (String.intercalate "=" (parts.drop 1))) true
  else cluster a (s.toList.drop 1)

def incompatible (x y : String) : Bool :=
  [["force-colorization","color"],["force-colorization","decorations"],
   ["line-range","diff"],["show-all","language"],["list-languages","list-themes"]].any
   fun pair => pair.contains x && x != y && pair.contains y

def checkConflicts (a : Args) : Result Args := do
  for (x,_) in a.opts do
    let cl := a.opts.filter (fun o => incompatible x o.1)
    if let some (y,_) := cl.head? then
      let remain := a.opts.filter (fun o => !incompatible x o.1)
      let against := if cl.length == 1 then " '" ++ label y ++ "'" else ":\n  " ++ String.intercalate "\n  " (cl.map (fun p => label p.1))
      throw (bad ("the argument '" ++ label x ++ "' cannot be used with" ++ against ++ usage { a with opts := remain }))
  return a

def parse (xs : List String) : Result Args := do
  let a ← xs.foldlM step {}
  if a.pending != "" then throw (missing a.pending)
  checkConflicts a

-- Shell-like quoting in the option file. Words are data, never commands.
def tokenize (s : String) : Result (List String) := do
  let mut words := []
  let mut word := ""
  let mut quote := none
  let mut escaped := false
  let mut active := false
  for ch in s.toList do
    if escaped then
      escaped := false
      word := word.push ch
    else if ch == '\\' && quote != some '\'' then
      escaped := true
      active := true
    else if quote == some ch then quote := none
    else if quote.isSome then word := word.push ch
    else if ch == '\'' || ch == '"' then
      quote := some ch
      active := true
    else if ch.isWhitespace then
      if active then words := word :: words
      active := false
      word := ""
    else if ch == '#' && !active then break
    else
      active := true
      word := word.push ch
  if quote.isSome || escaped then throw (batError "Could not parse configuration file")
  if active then words := word :: words
  return words.reverse

def envOpts (env : Options) : Options :=
  [("BAT_PAGING","paging"),("BAT_TABS","tabs"),("BAT_WIDTH","terminal-width"),
   ("BAT_STYLE","style"),("BAT_THEME","theme"),("BAT_THEME_LIGHT","theme-light"),
   ("BAT_THEME_DARK","theme-dark"),("BAT_PAGER","pager")].filterMap fun (key,k) =>
     (env.lookup key).map (fun v => (k,v))

def combine (cli : Args) (env : Options) (file : String) : Result Args := do
  let extra ← if has cli.opts "no-config" then pure []
    else if let some s := env.lookup "BAT_OPTS" then tokenize s
    else do
      let xs ← (file.splitOn "\n").mapM tokenize
      pure xs.flatten
  let cfg ← parse extra
  let eo := envOpts env
  for (k,v) in eo do validate k v
  checkConflicts { cli with opts := cfg.opts ++ eo ++ cli.opts, files := cfg.files ++ cli.files }

end Bat.Cli
