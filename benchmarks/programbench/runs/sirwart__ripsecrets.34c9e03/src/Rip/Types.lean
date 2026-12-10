import LojitaCtx.Posix.Types
namespace Rip.Types

/-- Expressions, preserving alternative order and capture numbering. -/
inductive Re where
  | eps
  | charP (accept : Char → Bool)
  | octet (accept : Char → Bool)
  | check (accept : Option Char → Option Char → Bool)
  | cat (a b : Re)
  | alt (a b : Re)
  | rep (a : Re) (lo : Nat) (hi : Option Nat) (greedy : Bool)
  | capture (n : Nat) (body : Re)
  deriving Inhabited

structure SyntaxErr where
  lo : Nat
  hi : Nat
  msg : String
  deriving Inhabited, Repr

/-- Character indices are zero-based, half-open. Capture ids start at one. -/
structure Found where
  start : Nat
  stop : Nat
  caps : List (Nat × Nat × Nat)
  deriving Inhabited, Repr

structure Opts where
  paths : List String := []
  patterns : List String := []
  onlyMatching : Bool := false
  strictIgnore : Bool := false
  install : Bool := false
  deriving Inhabited, Repr

/-- A cheap *necessary* condition only; positive hits are checked with the regex. -/
inductive Trigger where
  | literal (anyOf : List String)
  | assignment

/-- Ordered signatures and their case-sensitive trigger literals. -/
def signatures : List (String × Trigger) := [
  ("[A-Za-z]+://\\S{3,50}:(\\S{8,50})@[\\dA-Za-z#%&+./:=?_~-]+", .literal ["://"]),
  ("\\beyJ[\\dA-Za-z=_-]+(?:\\.[\\dA-Za-z=_-]{3,}){1,4}", .literal ["eyJ"]),
  ("(?:gh[oprsu]|github_pat)_[\\dA-Za-z_]{36}", .literal ["gh","github_pat"]),
  ("glpat-[\\dA-Za-z_=-]{20,22}", .literal ["glpat-"]),
  ("[rs]k_live_[\\dA-Za-z]{24,247}", .literal ["k_live_"]),
  ("sq0i[a-z]{2}-[\\dA-Za-z_-]{22,43}", .literal ["sq0i"]),
  ("sq0c[a-z]{2}-[\\dA-Za-z_-]{40,50}", .literal ["sq0c"]),
  ("EAAA[\\dA-Za-z+=-]{60}", .literal ["EAAA"]),
  ("AccountKey=[\\d+/=A-Za-z]{88}", .literal ["AccountKey="]),
  ("AIzaSy[\\dA-Za-z_-]{33}", .literal ["AIzaSy"]),
  ("npm_[\\dA-Za-z]{36}", .literal ["npm_"]),
  ("//.+/:_authToken=[\\dA-Za-z_-]+", .literal ["/:_authToken="]),
  ("xox[aboprs]-(?:\\d+-)+[\\da-z]+", .literal ["xox"]),
  ("<master>\\{[\\dA-Za-z]+\\\\}</master>", .literal ["<master>"]),
  ("https://hooks\\.slack\\.com/services/T[\\dA-Za-z_]+/B[\\dA-Za-z_]+/[\\dA-Za-z_]+", .literal ["https://hooks.slack.com/services/"]),
  ("SG\\.[\\dA-Za-z_-]{22}\\.[\\dA-Za-z_-]{43}", .literal ["SG."]),
  ("(?:AC|SK)[\\da-z]{32}", .literal ["AC","SK"]),
  ("[\\da-f]{32}-us\\d{1,2}", .literal ["-us"]),
  ("s-s4t2(?:af|ud)-[\\da-f]{64}", .literal ["s-s4t2"]),
  ("PuTTY-User-Key-File-2", .literal ["PuTTY-User-Key-File-2"]),
  ("AGE-SECRET-KEY-1[\\dA-Z]{58}", .literal ["AGE-SECRET-KEY-1"]),
  ("-{5}BEGIN DSA PRIVATE KEY-{5}(?:$|[^-]{63,}-{5}END)", .literal ["BEGIN DSA PRIVATE KEY"]),
  ("-{5}BEGIN EC PRIVATE KEY-{5}(?:$|[^-]{63,}-{5}END)", .literal ["BEGIN EC PRIVATE KEY"]),
  ("-{5}BEGIN OPENSSH PRIVATE KEY-{5}(?:$|[^-]{63,}-{5}END)", .literal ["BEGIN OPENSSH PRIVATE KEY"]),
  ("-{5}BEGIN PGP PRIVATE KEY BLOCK-{5}(?:$|[^-]{63,}-{5}END)", .literal ["BEGIN PGP PRIVATE KEY BLOCK"]),
  ("-{5}BEGIN PRIVATE KEY-{5}(?:$|[^-]{63,}-{5}END)", .literal ["BEGIN PRIVATE KEY"]),
  ("-{5}BEGIN RSA PRIVATE KEY-{5}(?:$|[^-]{63,}-{5}END)", .literal ["BEGIN RSA PRIVATE KEY"]),
  ("-{5}BEGIN SSH2 ENCRYPTED PRIVATE KEY-{5}(?:$|[^-]{63,}-{5}END)", .literal ["BEGIN SSH2 ENCRYPTED PRIVATE KEY"]),
  ("(?i:key|token|secret|password)\\w*[\"']?]?\\s*(?:[:=]|:=|=>|<-|>)\\s*[\\t \"'`]?([\\w+./=~\\-\\\\`^]{15,90})(?:[\\t\\n \"'`]|</|$)", .assignment)]

def builtins : String := String.intercalate "|" (signatures.map Prod.fst)
def expression (extra : List String) : String :=
  "(" ++ String.intercalate "|" (builtins :: extra) ++ ")"

end Rip.Types
