import Chrom.Types
import Chrom.ProgScan
import Chrom.ProgWords
namespace Chrom.ProgFamilyBase

open Chrom.Types Chrom.ProgScan Chrom.ProgWords

inductive Lang where
  | sharp | kt | scala | swift | rb | php | dart | zig | lua | julia | haskell
  | elixir | perl | groovy | rlang | sql | generic
  deriving BEq, Inhabited

def language : String → Lang
  | "c#" | "csharp" => .sharp
  | "kotlin" => .kt
  | "scala" => .scala
  | "swift" => .swift
  | "ruby" | "rb" => .rb
  | "php" => .php
  | "dart" => .dart
  | "zig" => .zig
  | "lua" => .lua
  | "julia" => .julia
  | "haskell" => .haskell
  | "elixir" => .elixir
  | "perl" => .perl
  | "groovy" => .groovy
  | "r" | "s" => .rlang
  | "sql" | "mysql" | "transact-sql" | "postgresql" | "plpgsql" => .sql
  | _ => .generic

def wordKind (l : Lang) (w : String) : String :=
  let groups := match l with
    | .sharp => wordscsharp | .kt => wordskotlin | .swift => wordsswift | .scala => wordsscala
    | .dart => wordsdart | .zig => wordszig | .lua => wordslua | .rb => wordsruby
    | .php => wordsphp | .julia => wordsjulia | .haskell => wordshaskell | .groovy => wordsgroovy
    | .elixir => wordselixir | .perl => wordsperl | .rlang => wordsr | .sql => wordssql
    | .generic => [("Keyword","if else for while do return end in as match case switch await async try catch then break continue import using package namespace with begin yield from let var class fn def function".splitOn " "),
       ("KeywordConstant",["true","false","nil","null","None","True","False"]),
       ("KeywordType",["int","string","bool","float","void"])]
  let dflt := match l with
    | .php => "NameOther"
    | .rb => if (atC w.toList).isUpper then "NameConstant" else "Name"
    | .scala => if !(atC w.toList).isLower then "NameClass" else "Name"
    | .haskell => if (atC w.toList).isUpper then "KeywordType" else "Name"
    | .elixir => if (atC w.toList).isUpper then "NameClass" else "Name"
    | _ => "Name"
  classify (if [.php,.sql].contains l then w.toLower else w) dflt groups

def wsKind (l : Lang) := if l == .sql || l == .zig then "TextWhitespace" else "Text"

def hasSlashComments (l : Lang) :=
  [.sharp,.kt,.scala,.swift,.php,.dart,.zig,.groovy,.generic].contains l

def nameStart (l : Lang) (c : Char) := idStart c ||
  (c == '$' && [.scala,.dart,.groovy].contains l) || (c == '\\' && l == .php)

def nameChar (l : Lang) (c : Char) := ident c ||
  (c == '$' && [.scala,.dart,.groovy].contains l) || (c == '\\' && l == .php) ||
  (c == '.' && [.rlang,.lua].contains l) || (c == '\'' && l == .haskell)

def number (l : Lang) (s : Cs) : String × Nat := Id.run do
  let under := [.sharp,.kt,.swift,.zig,.rb,.php,.haskell,.elixir,.julia,.perl].contains l
  let ds := fun c => decimal c || (under && c == '_')
  let normalK := if [.sharp,.dart,.rlang].contains l then "LiteralNumber" else "LiteralNumberInteger"
  let endSz := fun (i : Nat) =>
    if l == .kt then count (charIn "uUlL") (s.drop i)
    else if l == .sharp then count (charIn "uUlLmMdDfF") (s.drop i)
    else if l == .rlang && charIn "Li" (atC s i) then 1
    else if [.scala,.groovy].contains l && charIn "lL" (atC s i) then 1 else 0
  if l != .sql then
    if let some (k,n) := baseNum s "xX" (if l == .sharp then normalK else "LiteralNumberHex") hex under then
      return (k,n+endSz n)
    if [.kt,.zig,.swift,.rb,.perl,.elixir,.haskell,.julia].contains l then
      if let some (k,n) := baseNum s "bB" "LiteralNumberBin" binary under then return (k,n+endSz n)
    if [.swift,.zig,.php,.haskell,.elixir,.julia].contains l then
      if let some (k,n) := baseNum s "oO" "LiteralNumberOct" octal under then return (k,n)
    if [.perl,.php,.rb].contains l && has s '0' && octal (atC s 1) then
      return ("LiteralNumberOct",count (fun c => octal c || c == '_') s)
  let n := count ds s
  let r := s.drop n
  let dot := ![.rb,.sql].contains l && has r '.' && decimal (atC r 1)
  let m := if dot then 1+count ds (r.drop 1) else 0
  let e := if l == .sql || (!dot && [.scala,.elixir,.groovy].contains l) || (l == .rb && !has r 'e') then 0 else exponent (r.drop m)
  let i := n+m+e
  let fsuf := [.kt,.scala,.groovy].contains l && charIn "fF" (atC s i)
  if dot || e > 0 || fsuf then return (if l == .rb || [.dart,.sharp,.rlang].contains l then normalK else "LiteralNumberFloat",
      i+(if fsuf then 1 else endSz i))
  return (normalK,n+endSz n)

def leadingDot (l : Lang) := [.kt,.lua,.rlang,.julia,.perl].contains l

def symbols (l : Lang) (s : Cs) : String × Nat := Id.run do
  let c := atC s
  if l == .kt then
    if let some op := findOp s ["!==","===","++","--","+=","-=","*=","/=","%=","&&","||","==","!=",">=","<=","->","..","::","?.","?:","!!","!is","!in"] then
      return ("Operator",op.length)
  if l == .swift && starts s "->" then return ("Punctuation",2)
  if l == .haskell then
    if starts s "()" || starts s "[]" then return ("NameBuiltin",2)
    if let some op := findOp s ["::","->","=>","<-","..","\\"] then return ("OperatorWord",op.length)
    if c == '=' && !(charIn "+-*/%=!~&|^<>#?" (atC s 1)) then return ("OperatorWord",1)
  if l == .scala && starts s "=>" then return ("Keyword",2)
  if l == .scala && c == '=' && atC s 1 != '=' then return ("Keyword",1)
  if (l == .zig || l == .lua) && starts s ".." then return ("Operator",2)
  let punct := match l with
    | .sharp | .kt => "+-*/%&|^<>=!~:;.,?(){}[]"
    | .scala => ""
    | .groovy => ";"
    | .swift => ".:;?,#@(){}[]="
    | .rb => ":;,?(){}"
    | .php => ";,(){}[]"
    | .elixir => ":;,(){}[]"
    | .rlang | .perl => ";,(){}[]"
    | .lua | .zig => ":;.,(){}[]"
    | .dart => ";.,(){}[]"
    | .haskell => ";,(){}[]"
    | _ => ";.,(){}[]"
  let ops := match l with
    | .lua => "+-*/%&|^<>=~#"
    | .elixir => ".+-*/%&|^<>=!~@?"
    | .scala | .groovy => "+-*/%&|^<>=!~:;.,?(){}[]#"
    | .perl | .rb | .php => ".+-*/%$@&|^<>=!~:[]?"
    | .rlang | .julia | .haskell => ".+-*/%$@&|^<>=!~:#?\\"
    | _ => "+-*/%&|^<>=!~:?"
  if charIn punct c then return ("Punctuation",1)
  if charIn ops c then return ("Operator",1)
  return ("Error",1)

def namedAfter (l : Lang) (w : String) : String :=
  match l with
  | .sharp =>
    if w == "using" || w == "namespace" then "NameNamespace" else if ["class","struct","interface"].contains w then "NameClass" else ""
  | .kt =>
    if ["class","object","interface"].contains w then "NameClass" else if w == "fun" then "NameFunction"
    else if w == "val" || w == "var" then "NameProperty" else if w == "import" || w == "package" then "NameNamespace" else ""
  | .swift =>
    if ["class","struct","protocol","extension","enum","import","typealias"].contains w then "NameClass"
    else if w == "func" then "NameFunction" else if w == "let" || w == "var" then "NameVariable" else ""
  | .scala | .groovy =>
    if w == "import" || w == "package" then "NameNamespace" else if ["trait","class","interface","object"].contains w then "NameClass" else ""
  | .dart => if w == "class" then "NameClass" else ""
  | .php => if w == "class" then "NameClass" else if w == "function" then "NameFunction" else ""
  | .rb => if w == "def" then "NameFunction" else if w == "class" then "NameClass" else if w == "module" then "NameNamespace" else ""
  | .lua => if w == "function" then "NameFunction" else if w == "goto" then "NameLabel" else ""
  | .perl => if w == "sub" then "NameFunction" else if w == "use" || w == "package" then "NameNamespace" else ""
  | .haskell => if w == "module" || w == "import" then "NameNamespace" else ""
  | .julia => if w == "struct" then "KeywordType" else ""
  | _ => ""

def stringKind (l : Lang) (c : Char) : String :=
  if [.rb,.php,.dart,.elixir,.kt,.groovy,.lua,.sql].contains l then
    if c == '"' then "LiteralStringDouble" else "LiteralStringSingle"
  else "LiteralString"

def isCharQuote (l : Lang) := [.sharp,.kt,.swift,.scala,.zig,.haskell,.julia].contains l

structure Lit where
  q : Char
  triple : Bool
  kind : String
  rawLit : Bool
  interp : Bool
  deriving Inhabited
def Lit.delim (lt : Lit) : String := String.ofList (List.replicate (if lt.triple then 3 else 1) lt.q)

end Chrom.ProgFamilyBase

