import Fig.Types
namespace Fig.Cli

open Fig.Types

structure Result where
  cfg : Config
  msg : Option (List UInt8)
  immediate : Option (UInt32 × String × String)

private def usage (name : String) : String :=
  "Usage: " ++ name ++ " [ -cklnoprstvxDELNRSWX ] [ -d fontdirectory ]\n" ++
  "              [ -f fontfile ] [ -m smushmode ] [ -w outputwidth ]\n" ++
  "              [ -C controlfile ] [ -I infocode ] [ message ]\n"

private def versionText : String :=
  "FIGlet Copyright (C) 1991-2012 Glenn Chappell, Ian Chai, John Cowan,\n" ++
  "Christiaan Keet and Claudio Matsuoka\n" ++
  "Internet: <info@figlet.org> Version: 2.2.5, date: 31 May 2012\n\n" ++
  "FIGlet, along with the various FIGlet fonts and documentation, may be\n" ++
  "freely copied and distributed.\n\n" ++
  "If you use FIGlet, please send an e-mail message to <info@figlet.org>.\n\n" ++
  "The latest version of FIGlet is available from the web site,\n\thttp://www.figlet.org/\n\n"

private def removedText : String :=
  "\nBecause of numerous incompatibilities, the \"-F\" option has been\n" ++
  "removed.  It has been replaced by the \"figlist\" program, which is now\n" ++
  "included in the basic FIGlet package.  \"figlist\" is also available\n" ++
  "from  http://www.figlet.org/under UNIX utilities.\n"

private def nameOf (prog : String) : String :=
  (prog.splitOn "/").getLast?.getD prog

-- Linux atoi: parse the initial decimal subject as a signed long, then narrow
-- to a signed int. Saturating the magnitude also bounds work on long numerals.
private def magnitude (limit acc : Nat) : List Char → Nat
  | [] => acc
  | c :: cs =>
    if c.isDigit then magnitude limit (min limit (10 * acc + (c.toNat - 48))) cs
    else acc

private def intValue (neg : Bool) (digits : List Char) : Int :=
  let cap := if neg then 9223372036854775808 else 9223372036854775807
  let m : Int := Int.ofNat (magnitude cap 0 digits)
  let i := (if neg then -m else m) % 4294967296
  if i < 2147483648 then i else i - 4294967296

private def atoi (s : String) : Int :=
  let chars := s.toList.dropWhile fun c =>
    c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)
  match chars with
  | '-' :: cs => intValue true cs
  | '+' :: cs => intValue false cs
  | cs => intValue false cs

private inductive Problem where
  | invalid (flag : Char)
  | missing (flag : Char)
  | removed

-- In the scanner both the operands and cfg.controls are held newest first.
private def expose (cfg : Config) : Config :=
  { cfg with controls := cfg.controls.reverse }

private def failure (prog : String) (cfg : Config) (p : Problem) : Result :=
  let name := nameOf prog
  let help := usage name
  let err := match p with
    | .invalid c => prog ++ ": invalid option -- '" ++ String.singleton c ++ "'\n" ++ help
    | .missing c => prog ++ ": option requires an argument -- '" ++ String.singleton c ++ "'\n" ++ help
    | .removed => name ++ ": illegal option -- F\n" ++ help ++ removedText
  ⟨expose cfg, none, some (1, "", err)⟩

private def infoText (prog : String) (cfg : Config) : String :=
  match cfg.info with
  | 0 => versionText ++ usage (nameOf prog)
  | 1 => "20205\n"
  | 2 => cfg.directory ++ "\n"
  | 3 => fontStem cfg.font ++ "\n"
  | 4 => toString cfg.width ++ "\n"
  | 5 => "flf2 tlf2\n"
  | _ => ""

private def message (revWords : List String) : Option (List UInt8) :=
  match revWords with
  | [] => none
  | last :: before =>
    some (before.foldl (fun acc s =>
      argBytes s ++ ((if s.isEmpty then 10 else 32) :: acc)) (argBytes last))

private def finish (prog : String) (cfg : Config) (revWords : List String) : Result :=
  let cfg := expose cfg
  if cfg.info < 0 then ⟨cfg, message revWords, none⟩
  else ⟨cfg, none, some (0, infoText prog cfg, "")⟩

private inductive Cluster where
  | done (cfg : Config)
  | need (cfg : Config) (flag : Char) (set : String → Config)
  | error (cfg : Config) (p : Problem)

-- An option with an argument ends the cluster. Its argument is either all
-- remaining characters of this token or exactly one token from argv.
private def parameter (cfg : Config) (flag : Char) (tail : List Char)
    (set : String → Config) : Cluster :=
  match tail with
  | [] => .need cfg flag set
  | _ :: _ => .done (set (String.ofList tail))

private def cluster (cols : Option Nat) (cfg : Config) : List Char → Cluster
  | [] => .done cfg
  | c :: cs =>
    match c with
    | 'c' => cluster cols { cfg with justify := .center } cs
    | 'l' => cluster cols { cfg with justify := .left } cs
    | 'r' => cluster cols { cfg with justify := .right } cs
    | 'x' => cluster cols { cfg with justify := .auto } cs
    | 'L' => cluster cols { cfg with direction := .ltr } cs
    | 'R' => cluster cols { cfg with direction := .rtl } cs
    | 'X' => cluster cols { cfg with direction := .auto } cs
    | 'W' => cluster cols { cfg with layout := .full } cs
    | 'k' => cluster cols { cfg with layout := .kern } cs
    | 'o' => cluster cols { cfg with layout := .universal } cs
    | 's' => cluster cols { cfg with layout := .font } cs
    | 'S' => cluster cols { cfg with layout := .force } cs
    | 'p' => cluster cols { cfg with paragraph := true } cs
    | 'n' => cluster cols { cfg with paragraph := false } cs
    | 'D' => cluster cols { cfg with german := true } cs
    | 'E' => cluster cols { cfg with german := false } cs
    | 'N' => cluster cols { cfg with controls := [] } cs
    | 'v' => cluster cols { cfg with info := 0 } cs
    | 't' => cluster cols { cfg with width := cols.getD cfg.width } cs
    | 'A' => cluster cols cfg cs
    | 'd' => parameter cfg c cs fun v => { cfg with directory := v }
    | 'f' => parameter cfg c cs fun v => { cfg with font := v }
    | 'C' => parameter cfg c cs fun v => { cfg with controls := v :: cfg.controls }
    | 'm' => parameter cfg c cs fun v => { cfg with layout := .explicit (atoi v) }
    | 'w' => parameter cfg c cs fun v =>
      let w := atoi v
      if w > 0 then { cfg with width := w.toNat } else cfg
    | 'I' => parameter cfg c cs fun v => { cfg with info := atoi v }
    | 'F' => .error cfg .removed
    | _ => .error cfg (.invalid c)

-- Stable GNU-style permutation without rearranging argv: save operands as we
-- encounter them, keeping them out of the stream from which arguments are taken.
private def scan (prog : String) (cols : Option Nat) (strict : Bool) (cfg : Config)
    (revWords : List String) : List String → Result
  | [] => finish prog cfg revWords
  | word :: words =>
    match word.toList with
    | ['-', '-'] => finish prog cfg (words.foldl (fun acc w => w :: acc) revWords)
    | '-' :: c :: cs =>
      match cluster cols cfg (c :: cs) with
      | .done next => scan prog cols strict next revWords words
      | .error next p => failure prog next p
      | .need next flag set =>
        match words with
        | [] => failure prog next (.missing flag)
        | v :: rest => scan prog cols strict (set v) revWords rest
    | _ => if strict then finish prog cfg (words.foldl (fun acc w => w :: acc) (word :: revWords))
           else scan prog cols strict cfg (word :: revWords) words

def parseViews (prog : String) (args : List String) (cols : Option Nat := none)
    (strict : Bool := false) : Result :=
  scan prog cols strict {} [] args

def parse (prog : String) (args : List String) (cols : Option Nat := none) : Result :=
  parseViews (argView (bytes prog)) (args.map (fun s => argView (bytes s))) cols

end Fig.Cli
