import Chrom.Types
import Chrom.ProgScan
import Chrom.ProgFamilyBase
namespace Chrom.ProgFamily

open Chrom.Types Chrom.ProgScan Chrom.ProgFamilyBase

inductive Mode where
  | lit (lt : Lit)
  | inner (openC close : Char) (depth : Nat)
  deriving Inhabited
structure St where
  modes : List Mode := []
  expect : String := ""
  bol : Bool := true
  initial : Bool := true
  afterDot : Bool := false
  afterType : Bool := false
  regexAllowed : Bool := true
  deriving Inhabited

def varLen (cs : Cs) : Nat := if idStart (atC cs) then count ident cs else 0

def strStep (l : Lang) (lt : Lit) (modes : List Mode) (c : Char) (tail : Cs) : St × Frag := Id.run do
  let s := c::tail
  let stay : St := {modes := .lit lt :: modes, initial := false, bol := false}
  let take := fun k n => (stay,part k s n)
  let inner := fun o cl n => ({stay with modes := .inner o cl 0 :: stay.modes},part "LiteralStringInterpol" s n)
  if starts s lt.delim then
    if !lt.triple && atC tail == lt.q && ((l == .sharp && lt.rawLit) || l == .sql) then
      return take lt.kind 2
    return ({stay with modes := modes, regexAllowed := false},part lt.kind s lt.delim.length)
  if lt.interp then
    if (l == .rb || l == .elixir) && starts s "#{" then return inner '{' '}' 2
    if l == .rb && c == '#' && charIn "$@" (atC tail) && idStart (atC tail 1) then
      return take "LiteralStringInterpol" (2+varLen (tail.drop 1))
    if l == .swift && starts s "\\(" then return inner '(' ')' 2
    if l == .julia && starts s "$(" then return inner '(' ')' 2
    if [.scala,.dart,.php,.kt].contains l && starts s "${" then
      if l == .kt then
        if let some n := endDelim "}" false false (tail.drop 1) then return take "LiteralStringInterpol" (2+n)
      else return inner '{' '}' 2
    if l == .php && starts s "{$" then return inner '{' '}' 1
    if c == '$' && [.dart,.scala,.php,.kt,.julia].contains l && idStart (atC tail) then
      let n := count ident tail
      if l == .dart then return (stay,prepend "LiteralStringInterpol" "$" (part "Name" tail n))
      return take "LiteralStringInterpol" (n+1)
  if !lt.rawLit && c == '\\' && !tail.isEmpty then
    let e := atC tail
    if [.scala,.groovy,.rlang,.perl,.sharp,.sql].contains l then return take lt.kind 2
    if lt.q == '\'' && [.rb,.php].contains l && e != '\\' && e != '\'' then return take lt.kind 2
    let n := escLen s "abfnrtv\\\"'$#\n"
    return take (if n == 0 then lt.kind else "LiteralStringEscape") (max 2 n)
  let n := 1+count (fun d => d != lt.q && d != '\\' && (!lt.interp || !(charIn "#$\u007b" d))) tail
  return take lt.kind n

def longBracket (cs : Cs) : Option Nat := do
  if !has cs '[' then none else
    let n := count (· == '=') (cs.drop 1)
    if atC cs (n+1) != '[' then none else
      let cl := "]" ++ String.ofList (List.replicate n '=') ++ "]"
      let m ← endDelim cl false false (cs.drop (n+2))
      return n+2+m

def rubyRegLen (s : Cs) : Nat :=
  match endDelim "/" true true (s.drop 1) with
  | none => 0
  | some n => n+1+count (charIn "eimnosux") (s.drop (1+n))

def wordLen (l : Lang) (s : Cs) : Nat :=
  let n := count (nameChar l) s
  if l == .elixir && (atC s).isUpper then
    let rec qualified : Cs → Nat → Nat
      | '.' :: d :: r, k => if d.isUpper then qualified r (k+2) else k
      | d :: r, k => if ident d then qualified r (k+1) else k
      | [], k => k
    qualified s 0
  else if [.rb,.elixir,.julia].contains l && charIn "!?" (atC s n) && atC s (n+1) != '=' then n+1
  else if l == .lua then
    let rec more (cs : Cs) (m : Nat) : Nat :=
      match cs with
      | [] => m
      | '.'::d::rest => if idStart d then more rest (m+2) else m
      | d::rest => if ident d then more rest (m+1) else m
    more s 0
  else n

def step (l : Lang) (st : St) (c : Char) (tail : Cs) : St × Frag := Id.run do
  let s := c::tail
  let state := {st with initial := false}
  let normal := {state with expect := "", bol := false, afterDot := false, afterType := false, regexAllowed := false}
  let take := fun (next : St) k n => (next,part k s n)
  let tok := take normal
  match st.modes with
  | .lit lt :: modes => return strStep l lt modes c tail
  | .inner o cl n :: modes =>
    if c == cl && n == 0 then return take {normal with modes := modes} "LiteralStringInterpol" 1
    if c == cl || c == o then
      let (k,_) := symbols l s
      return take {normal with modes := .inner o cl (if c == cl then n-1 else n+1) :: modes} k 1
  | [] => pure ()
  if white c then
    let n := count white s
    return take {state with bol := atC s (n-1) == '\n', regexAllowed := st.regexAllowed || (s.take n).contains '\n', afterDot := false} (wsKind l) n
  if st.initial && starts s "#!" then
    if [.rb,.perl].contains l then return tok "CommentHashbang" (lineLen s)
    if [.dart,.groovy,.lua].contains l then return tok "CommentPreproc" (lineLen s)
  if l == .php && starts s "?>" then
    let rest := s.drop 2
    return (normal,prepend "CommentPreproc" "?>" (part "Error" rest rest.length))
  if [.kt,.groovy,.sharp].contains l && starts s "\\\n" then return tok "Text" 2
  if l == .lua then
    if starts s "--[" then
      if let some n := longBracket (s.drop 2) then return tok "CommentMultiline" (2+n)
    if let some n := longBracket s then return tok "LiteralString" n
  let slash := hasSlashComments l && starts s "//"
  let hash := c == '#' && [.rb,.perl,.rlang,.elixir,.julia,.php,.generic].contains l
  let dash := starts s "--" && [.haskell,.lua,.sql].contains l
  if l == .julia && starts s "#=" then return tok "CommentMultiline" (2+(endDelim "=#" false false (s.drop 2)).getD (s.drop 2).length)
  if l == .haskell && starts s "{-" then return tok "CommentMultiline" (2+(endDelim "-}" false false (s.drop 2)).getD (s.drop 2).length)
  if slash || hash || dash then
    let incl := [.kt,.scala,.groovy,.php,.dart,.sql].contains l
    let k := if l == .julia then "Comment" else if [.sharp,.zig].contains l && (starts s "///" || (l == .zig && starts s "//!")) then "CommentSpecial" else "CommentSingle"
    return take {normal with bol := incl, regexAllowed := true} k (lineLen s incl)
  if l != .zig && (hasSlashComments l || l == .sql) && starts s "/*" then
    if let some n := endDelim "*/" false false (s.drop 2) then return tok "CommentMultiline" (2+n)
  if l == .sharp && c == '#' && !tail.isEmpty then
    let n := varLen tail
    let w := getS tail n
    if ["if","elif","else","endif","region","endregion","define","undef","line","error","warning","pragma","nullable"].contains w then return tok "CommentPreproc" (n+1)
  if l == .sharp && c == '[' && st.bol then
    if let some n := endDelim "]" false true tail then return tok "NameAttribute" (1+n)
  if [.rb,.perl].contains l && c == '/' && st.regexAllowed then
    let n := rubyRegLen s
    if n > 0 then return tok "LiteralStringRegex" n
  if l == .rb && c == '%' then
    let tag := charIn "qQrwWishIx" (atC tail)
    let a := if tag then 2 else 1
    let d := atC s a
    if d != '\x00' && !ident d && !white d then
      let cl := match d with | '(' => ')' | '{' => '}' | '<' => '>' | '[' => ']' | d2 => d2
      if let some n := endDelim (String.singleton cl) true false (s.drop (a+1)) then
        return tok (if atC tail == 'r' then "LiteralStringRegex" else "LiteralStringOther") (a+1+n)
  let a := if l == .sharp && (starts s "$@\"" || starts s "@$\"") then 2
    else if l == .sharp && (starts s "@\"" || starts s "$\"") then 1
    else if l == .scala && starts s "raw\"" then 3
    else if (l == .scala && charIn "sf" c && has tail '"') || (l == .dart && c == 'r' && charIn "'\"" (atC tail)) then 1
    else 0
  let q := atC s a
  if q == '\'' && isCharQuote l then
    let r := s.drop (a+1)
    let n := if has r '\\' then max 2 (escLen r "abfnrtv\"'\\") else 1
    if l != .swift && atC r n == '\'' then return tok "LiteralStringChar" (a+n+2)
    if l == .scala && idStart (atC r) then return tok "TextSymbol" (2+count ident (r.drop 1))
    return tok "Error" 1
  if q == '"' || q == '\'' then
    let triple := [.kt,.scala,.swift,.groovy,.elixir,.julia,.dart].contains l && atC s (a+1) == q && atC s (a+2) == q
    let rawLit := (l == .sharp && (getS s a).contains '@') || (l == .dart && a == 1) || (l == .kt && triple)
    let interp := (l == .scala && a > 0) || ((q == '"' || [.elixir,.dart].contains l) && !rawLit &&
      [.rb,.elixir,.swift,.php,.kt,.dart,.julia].contains l) || (l == .kt && triple)
    let k := stringKind l q
    return take {normal with modes := .lit ⟨q,triple,k,rawLit,interp⟩ :: st.modes} k (a+(if triple then 3 else 1))
  if l == .kt && c.toNat == 96 then
    if let some n := endDelim (String.singleton c) false true tail then return tok (if st.expect.isEmpty then "Name" else st.expect) (1+n)
  if c == '@' && [.kt,.groovy,.sharp,.zig,.swift,.julia,.scala].contains l then
    let w := getS tail (varLen tail)
    if !w.isEmpty then
      if l == .swift then
        if ["objc","available","IBAction","IBOutlet","UIApplicationMain","escaping","autoclosure","discardableResult"].contains w then return tok "KeywordReserved" (1+w.length)
      else return tok (if l == .sharp then "Name" else if l == .zig then "NameBuiltin" else "NameDecorator") (1+w.length)
  if l == .rb && starts s "@@" then return tok "NameVariableClass" (2+varLen (s.drop 2))
  if c == '@' && l == .rb then return tok "NameVariableInstance" (1+varLen tail)
  if c == '$' && (l == .php || l == .rb) && idStart (atC tail) then return tok (if l == .php then "NameVariable" else "NameVariableGlobal") (1+varLen tail)
  if l == .perl && charIn "$@%" c then return tok "NameVariable" (1+varLen tail)
  if l == .php && (starts s "::" || starts s "->") then return take {normal with expect := "NameAttribute"} "Operator" 2
  if l == .lua && starts s "::" then
    let w := count ident (s.drop 2)
    if starts (s.drop (2+w)) "::" then return (normal,prepend "Punctuation" "::" (prepend "NameLabel" (getS (s.drop 2) w) (part "Punctuation" (s.drop (2+w)) 2)))
  if [.elixir,.rb].contains l && c == ':' && idStart (atC tail) then return tok "LiteralStringSymbol" (1+wordLen l tail)
  if l == .rb && starts s "::" then return take {normal with afterDot := true} "Operator" 2
  if l == .scala && st.afterType && c == '=' then return tok "Operator" 1
  if l == .scala && st.afterType && c == ',' then return take {normal with expect := "KeywordType"} "Text" 1
  if l == .scala && c == ':' then return take {normal with expect := "KeywordType"} "Keyword" 1
  if l == .scala && c == '[' then return take {normal with expect := "KeywordType"} "Operator" 1
  if l == .groovy && c == '.' && nameStart l (atC tail) then return (normal,prepend "Operator" "." (part "NameAttribute" tail (wordLen l tail)))
  if l == .elixir && starts s "%{" then return tok "Punctuation" 2
  if l == .rlang && charIn "+-" c && (decimal (atC tail) || (has tail '.' && decimal (atC tail 1))) then
    let (_,n) := number l tail
    return tok "LiteralNumber" (if starts tail "0x" then 2 else n+1)
  if decimal c || (leadingDot l && c == '.' && decimal (atC tail)) then
    let (k,n) := number l s
    return tok k n
  if nameStart l c || (l == .rlang && c == '.' && ident (atC tail)) then
    let n := wordLen l s
    let w := getS s n
    let r := s.drop n
    let key := if l == .php then w.toLower else w
    if !st.expect.isEmpty then
      if st.expect == "NameNamespace" then
        if l == .haskell && w == "qualified" then return take {normal with expect := st.expect} "Keyword" n
        let m := count (fun d => ident d || d == '.' || (d == '*' && [.groovy,.kt].contains l) || (d == ':' && [.rb,.perl].contains l)) s
        return tok st.expect (max m n)
      if l == .lua && st.expect == "NameFunction" then
        let m := count (fun d => ident d || d == '.' || d == ':') s
        let full := s.take m
        let lastName := (full.reverse.takeWhile ident).length
        if m > lastName then
          return (normal,prepend "NameClass" (getS s (m-lastName-1)) (prepend "Punctuation" (String.singleton (atC s (m-lastName-1))) (part "NameFunction" (s.drop (m-lastName)) lastName)))
      if l == .rb && st.expect == "NameFunction" && has r '.' then
        return ({normal with expect := st.expect},prepend "NameClass" w (part "Operator" r 1))
      return take {normal with afterType := st.expect == "KeywordType"} st.expect n
    let k := wordKind l w
    let want := namedAfter l key
    let nr := r.dropWhile white
    if l == .rb && has r ':' && !(starts r "::") then return (normal,prepend "LiteralStringSymbol" w (part "Punctuation" r 1))
    if l == .elixir && has r ':' && white (atC r 1) then return (normal,prepend "LiteralStringSymbol" w (part "Punctuation" r 1))
    if l == .sharp && k == "KeywordType" && has r '?' then return tok k (n+1)
    if l == .php && key == "function" && has nr '&' then
      return ({normal with expect := "NameFunction"},prepend "Keyword" w (prepend "Text" (String.ofList (r.takeWhile white)) (part "Operator" nr 1)))
    if l == .haskell && st.bol && k == "Name" then return tok "NameFunction" n
    if l == .zig && (c == 'u' || c == 'i') && !tail.isEmpty && (atC tail).isDigit && (w.toList.drop 1).all Char.isDigit then return tok "KeywordType" n
    if k == "Name" && [.rlang,.zig].contains l && has nr '(' then return tok "NameFunction" n
    if l == .rb && st.afterDot && k == "NameBuiltin" then return tok "Name" n
    if l == .scala && w == "_" then return tok "Keyword" n
    if l == .julia && starts s "mutable struct" && !ident (atC s 14) then return take {normal with expect := "KeywordType"} "Keyword" 14
    if l == .julia && starts s "abstract type" && !ident (atC s 13) then return take {normal with expect := "KeywordType"} "Keyword" 13
    return take {normal with expect := want, regexAllowed := k == "Keyword"} k n
  let (k,n) := symbols l s
  return take {normal with afterDot := c == '.', regexAllowed := k == "Operator" || charIn "([{,;" c} k n

def lex (lang src : String) : List Tok :=
  let l := language lang
  runSteps (step l) {} src (l == .php)

end Chrom.ProgFamily

