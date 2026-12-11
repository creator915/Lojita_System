import Chrom.Types
namespace Chrom.Scripts

open Chrom.Types

private abbrev Cs := List Char

private def tok (k : String) (v : Cs) : Tok := ⟨k, String.ofList v⟩
private def lit (k v : String) : Tok := ⟨k, v⟩
private def sw (s : String) (xs : Cs) := s.toList.isPrefixOf xs
private def hasC (s : String) (c : Char) := s.contains c
private def alpha (c : Char) := c.isAlpha || c == '_'
private def word (c : Char) := alpha c || c.isDigit
private def uword (c : Char) := word c || c.toNat ≥ 128
private def hex (c : Char) := c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')
private def oct (c : Char) := '0' ≤ c && c ≤ '7'
private def isWS (c : Char) := c.isWhitespace || c == '\x0b' || c == '\x0c'
private def space (c : Char) := c == ' ' || c == '\t'
private def member (v ws : String) := (ws.splitOn " ").contains v
private def split (p : Char → Bool) (s : Cs) := (s.takeWhile p, s.dropWhile p)
private def isHead (p : Char → Bool) : Cs → Bool
  | c :: _ => p c
  | [] => false
private def takeHead (p : Char → Bool) : Cs → Cs × Cs
  | c :: cs => if p c then ([c], cs) else ([], c :: cs)
  | [] => ([], [])
private def upto (sep : Cs) (escaped : Bool) : Cs → Cs → Option (Cs × Cs)
  | [], _ => none
  | c :: cs, acc =>
    if sep.isPrefixOf (c :: cs) then some (acc.reverse ++ sep, (c :: cs).drop sep.length)
    else if c == '\\' && escaped then
      match cs with
      | x :: rest => upto sep escaped rest (x :: c :: acc)
      | [] => none
    else upto sep escaped cs (c :: acc)

private def balance (op cl : Char) : Cs → Nat → Cs → Option (Cs × Cs)
  | [], _, _ => none
  | c :: cs, n, acc =>
    if c == '\\' then
      match cs with
      | x :: rest => balance op cl rest n (x :: c :: acc)
      | [] => none
    else if c == cl then
      if n == 0 then some ((c :: acc).reverse, cs)
      else balance op cl cs (n-1) (c :: acc)
    else balance op cl cs (if c == op then n+1 else n) (c :: acc)
private def closer : Char → Char
  | '(' => ')' | '{' => '}' | '[' => ']' | '<' => '>' | c => c

private abbrev Step (S : Type) := Cs × S × List Tok
private def one {S} (st : S) (k : String) (v rest : Cs) : Step S := (rest, st, [tok k v])
private def piece {S} (st : S) (k : String) (c : Char) (cs : Cs) (p : Char → Bool) : Step S :=
  one st k (c :: cs.takeWhile p) (cs.dropWhile p)
private abbrev Rule (S : Type) := Option Char → S → Char → Cs → Step S

private def walk {S} (step : Rule S) : Nat → Cs → Option Char → S → List Tok → List Tok
  | _, [], _, _, acc => acc.reverse
  | 0, s, _, _, acc => (tok "Error" s :: acc).reverse
  | n+1, c :: cs, prev, st, acc =>
    let (rest, next, ts) := step prev st c cs
    let (last, acc') := ts.foldl (fun (p, a) t =>
      if t.val.isEmpty then (p, a) else (some t.val.back, t :: a)) (prev, acc)
    walk step n rest last next acc'
private def scan {S} (step : Rule S) (st : S) (xs : Cs) : List Tok :=
  walk step (xs.length + 1) xs none st []
private def bol (p : Option Char) := p == none || p == some '\n'

-- A heredoc's terminator can be quoted and may follow a "<<-" introducer.
private def shHeredoc (cs : Cs) : Option (Cs × Cs) := do
  let (dash, r) := takeHead (· == '-') cs
  let (ws, r) := split space r
  let (q, r) := takeHead (hasC "'\\") r
  let (tag, r) := split uword r
  if tag.isEmpty then none else
    let (sq,r) := takeHead (· == '\'') r
    let (body, z) ← upto tag false r []
    return (['<','<'] ++ dash ++ ws ++ q ++ tag ++ sq ++ body, z)

private inductive Sh where
  | dbl | param | cmd | btick | arith
  deriving BEq

private def shBaseText (c : Char) : Bool :=
  !isWS c && !hasC "\\'\"\x60$()[]{}|;&=<" c
private def shVar (cs : Cs) : Option (Cs × Cs) :=
  match cs with
  | c :: r =>
    if alpha c then some ('$' :: c :: r.takeWhile uword, r.dropWhile uword)
    else if c.isDigit then some ('$' :: c :: r.takeWhile Char.isDigit, r.dropWhile Char.isDigit)
    else if hasC "@*#?$!-" c then some (['$',c],r)
    else none
  | [] => none

private def shKw (s : String) := member s "if fi else elif while for until case esac do done then function return continue select"
private def shBuiltin (s : String) := member s "alias bg bind break builtin caller cd command compgen complete declare dirs disown echo enable eval exec exit export false fc fg getopts hash help history jobs kill let local logout popd printf pushd pwd read readonly set shift shopt source suspend test time times trap true type typeset ulimit umask unalias unset wait"

private def shStep : Rule (List Sh) := fun prev st c cs => Id.run do
  let top := st.head?
  let pop := st.drop 1
  let oneC := fun (k : String) => one st k [c] cs
  if c == '$' then
    if sw "((" cs then return one (.arith :: st) "Keyword" "$((".toList (cs.drop 2)
    if sw "(" cs then return one (.cmd :: st) "Keyword" "$(".toList (cs.drop 1)
    if sw "{" cs then
      let (hash, r) := takeHead (· == '#') (cs.drop 1)
      return one (.param :: st) "LiteralStringInterpol" (['$','{'] ++ hash) r
    if let some (v,r) := shVar cs then return one st "NameVariable" v r
    if top != some .dbl then
      if sw "\"" cs then return one (.dbl :: st) "LiteralStringDouble" ['$','"'] (cs.drop 1)
      if sw "'" cs then
        if let some (v,r) := upto ['\''] true (cs.drop 1) [] then
          return one st "LiteralStringSingle" (['$','\''] ++ v) r
    return oneC "Text"
  if top == some .dbl then
    if c == '"' then return one pop "LiteralStringDouble" [c] cs
    if c == '\\' then
      if let x :: r := cs then return one st "LiteralStringDouble" [c,x] r
    return piece st "LiteralStringDouble" c cs (fun x => !hasC "\"\\$" x)
  if top == some .param then
    if c == '}' then return one pop "LiteralStringInterpol" [c] cs
    if c == ':' && sw "-" cs then return one st "Keyword" [c,'-'] (cs.drop 1)
    if c == ':' then return oneC "Punctuation"
    if uword c then return piece st "NameVariable" c cs uword
    if !hasC "\"'\x60\\" c then
      return piece st "Punctuation" c cs (fun x => !hasC ":}$\x60'\"\\" x)
  if top == some .cmd && c == ')' then return one pop "Keyword" [c] cs
  if top == some .arith then
    if c == ')' && sw ")" cs then return one pop "Keyword" [')',')'] (cs.drop 1)
    if c.isDigit then return piece st "LiteralNumber" c cs (fun x => x.isDigit || x == '#')
    if hasC "+-*/%&|^" c then return oneC "Operator"
  if c == '\x60' then
    return one (if top == some .btick then pop else .btick :: st) "LiteralStringBacktick" [c] cs
  if c == '"' then return one (.dbl :: st) "LiteralStringDouble" [c] cs
  if c == '\'' then
    if let some (v,r) := upto [c] false cs [] then return one st "LiteralStringSingle" (c :: v) r
    return oneC "Error"
  if c == '\\' then
    if let x :: r := cs then return one st "LiteralStringEscape" [c,x] r
    return oneC "Error"
  if c == '#' then
    let (line,r) := split (· != '\n') cs
    if prev.isNone && sw "!" cs && !r.isEmpty then
      return one st "CommentPreproc" (c :: line ++ ['\n']) (r.drop 1)
    return one st "CommentSingle" (c :: line) r
  if isWS c then return piece st "Text" c cs isWS
  if c == '<' then
    if sw "<<" cs then return one st "Operator" "<<<".toList (cs.drop 2)
    if sw "<" cs then
      if let some (v,r) := shHeredoc (cs.drop 1) then return one st "LiteralString" v r
    return oneC "Text"
  if hasC "{}[]()=" c then return oneC "Operator"
  if c == '|' || c == '&' then
    if cs.head? == some c then return one st "Operator" [c,c] (cs.drop 1)
    return oneC "Punctuation"
  if c == ';' then return oneC "Punctuation"
  if uword c then
    let (more, r) := split uword cs
    let v := c :: more
    let w := String.ofList v
    if shKw w then return one st "Keyword" v r
    if shBuiltin w && isHead (fun x => isWS x || hasC ")\x60" x) r then return one st "NameBuiltin" v r
    let (ws, r') := split isWS r
    if sw "=" r' || sw "+=" r' then
      let op := if sw "+=" r' then "+=" else "="
      return (r'.drop op.length, st, [tok "NameVariable" v, tok "Text" ws, lit "Operator" op])
    if c.isDigit && v.all Char.isDigit && (r.isEmpty || isHead (hasC " \n") r) then return one st "LiteralNumber" v r
  return piece st "Text" c cs shBaseText

private def bash (xs : Cs) := scan shStep [] xs


private def exponent (cs : Cs) (e : String := "eE") : Cs × Cs := Id.run do
  if let h :: t := cs then
    if hasC e h then
      let (sign, r) := takeHead (hasC "+-") t
      let (digits,r') := split Char.isDigit r
      if !digits.isEmpty then return (h :: sign ++ digits, r')
  return ([],cs)

-- Split a Docker shell fragment, retaining backslash-newline continuations.
private def commandLine : Cs → Cs → Cs × Cs
  | [], a => (a.reverse, [])
  | '\n' :: r, a => (a.reverse, '\n' :: r)
  | '\\' :: '\n' :: r, a => commandLine r ('\n' :: '\\' :: a)
  | c :: r, a => commandLine r (c :: a)

private def jsonStep : Rule Unit := fun _ st c cs => Id.run do
  if isWS c then return piece st "Text" c cs isWS
  if hasC "[]{},:" c then return one st "Punctuation" [c] cs
  if c == '"' then
    if let some (v,r) := upto [c] true cs [] then
      let key := sw ":" (r.dropWhile isWS)
      return one st (if key then "NameTag" else "LiteralStringDouble") (c :: v) r
  if c.isDigit || (c == '-' && isHead Char.isDigit cs) then
    let (ds,r) := split Char.isDigit cs
    let (frac,r') := if sw "." r && isHead Char.isDigit (r.drop 1) then
      ('.' :: (r.drop 1).takeWhile Char.isDigit, (r.drop 1).dropWhile Char.isDigit) else ([],r)
    let (e,z) := exponent r'
    return one st (if !frac.isEmpty || !e.isEmpty then "LiteralNumberFloat" else "LiteralNumberInteger") (c :: ds ++ frac ++ e) z
  for w in ["true","false","null"] do
    if sw w (c :: cs) then return one st "KeywordConstant" w.toList ((c :: cs).drop w.length)
  return one st "Error" [c] cs

private def dockerAssignments (optionFlag : Bool) : Nat → Cs → Cs → Cs × Cs
  | 0, xs, acc => (acc.reverse, xs)
  | n+1, xs, acc => Id.run do
    let (ws, r) := split isWS xs
    let lead := if optionFlag && sw "--" r then "--".toList else []
    let (v,r') := split uword (r.drop lead.length)
    if (!optionFlag || !lead.isEmpty) && !v.isEmpty && sw "=" r' then
      let (val, z) := split uword (r'.drop 1)
      if !val.isEmpty then
        return dockerAssignments optionFlag n z (val.reverse ++ '=' :: v.reverse ++ lead.reverse ++ ws.reverse ++ acc)
    return (acc.reverse ++ ws, r)

-- The image/path patterns finish on a word boundary, not necessarily at whitespace.
private def dockerWord (s : Cs) : Cs × Cs :=
  let raw := s.takeWhile (fun x => !isWS x)
  let keep := (raw.reverse.dropWhile (fun x => !word x)).reverse
  (keep,s.drop keep.length)

private def dockerStep : Rule Unit := fun _ st c cs => Id.run do
  let xs := c :: cs
  if c == '\n' then return one st "Error" [c] cs
  if c == '#' then return piece st "Comment" c cs (· != '\n')
  let low := (String.ofList (xs.take 12)).toUpper.toList
  for key in ["FROM","MAINTAINER","EXPOSE","WORKDIR","USER","STOPSIGNAL","VOLUME","CMD","SHELL","ENTRYPOINT","ONBUILD","ARG","ENV","LABEL","ADD","COPY","RUN","HEALTHCHECK"] do
    if sw key low then
      let r := xs.drop key.length
      let k := tok "Keyword" (xs.take key.length)
      let (ws,z) := split isWS r
      if member key "CMD SHELL ENTRYPOINT VOLUME" && sw "[" z then
        let line := (z.drop 1).takeWhile (· != '\n')
        if let some (vl,_) := upto [']'] false line [] then
          return (z.drop (vl.length+1), st, k :: tok "Text" ws :: scan jsonStep () ('[' :: vl))
      if member key "FROM MAINTAINER EXPOSE WORKDIR USER STOPSIGNAL VOLUME" then
        if let sp :: v :: more := r then
          if isWS sp && !isWS v then
            let (vs, after) := dockerWord (v :: more)
            if !vs.isEmpty then
              let ts := [k, tok "TextWhitespace" [sp], tok "LiteralString" vs]
              if key == "FROM" then
                if let sp2 :: a :: s :: sp3 :: b :: tail := after then
                  if isWS sp2 && a.toUpper == 'A' && s.toUpper == 'S' && isWS sp3 && !isWS b then
                    let (endV, zz) := dockerWord (b :: tail)
                    if !endV.isEmpty then
                      return (zz,st,ts ++ [tok "TextWhitespace" [sp2],tok "Keyword" [a,s],tok "TextWhitespace" [sp3],tok "LiteralString" endV])
              return (after,st,ts)
      else if key == "ONBUILD" then return (z,st,[k,tok "Text" ws])
      else if member key "ARG LABEL ENV HEALTHCHECK" then
        -- Only the leading simple name=value list is delegated as its own Bash fragment.
        let opt := key == "HEALTHCHECK"
        let start := if opt then z.drop 2 else z
        if !ws.isEmpty && (!opt || sw "--" z) && isHead uword start then
          let r' := start.dropWhile uword
          if sw "=" r' && isHead uword (r'.drop 1) then
            let (chunk, zz) := dockerAssignments opt (1 + (r.takeWhile (· != '\n')).length + ws.length) r []
            return (zz,st,k :: bash chunk)
        return (r,st,[k])
      else if key != "SHELL" then return (r,st,[k])
  let (line,r) := commandLine xs []
  return (r,st,bash line)

private def docker (xs : Cs) := scan dockerStep () xs


private inductive Mk where
  | root | deps | var | exporting
  deriving BEq

private def makeIdent (c : Char) := uword c || hasC "-.$(){}" c
private def mkAssign (s : Cs) : Option (Cs × Cs × String × Cs) := do
  let (name, x) := split makeIdent s
  let (ws, r) := split space x
  if name.isEmpty then none else
    let op ← [":=","+=","!=","?=","="].find? (fun op => sw op r)
    return (name, ws, op, r.drop op.length)

-- Collect an indented recipe block. Each recursive call consumes one character;
-- an unindented next line remains available to the outer Make lexer.
private def recipeLines : Cs → Bool → Cs → Cs × Cs
  | [], atStart, a => (if atStart then a.reverse else ('\n' :: a).reverse, [])
  | c :: cs, atStart, a =>
    if atStart && !isWS c then (a.reverse,c :: cs)
    else recipeLines cs (c == '\n') (c :: a)

private def mkStep (synthetic : Bool) : Rule (List Mk) := fun prev st c cs => Id.run do
  let xs := c :: cs
  if synthetic && c == '\n' && cs.isEmpty then return ([],st,[])
  let top := st.headD .root
  if sw "$(" xs then
    if top != .root || (!((mkAssign xs).isSome) && !(xs.takeWhile (· != '\n')).contains ':') then
      return one (.var :: st) "Keyword" "$(".toList (xs.drop 2)
  if top == .var then
    if c == ')' then return one (st.drop 1) "Keyword" [c] cs
    if alpha c then return piece st "NameVariable" c cs alpha
    return piece st "Text" c cs (fun x => !alpha x && !hasC "$)" x)
  if top == .deps then
    if c == '\n' then return one [] "Text" [c] cs
    if c == '\\' && sw "\n" cs then return one st "Text" [c,'\n'] (cs.drop 1)
    if hasC "|," c then return one st "Punctuation" [c] cs
    if alpha c then return piece st "Name" c cs alpha
    if c != '#' then return piece st "Text" c cs (fun x => !alpha x && !hasC "#|,$\\\n" x)
  if c == '#' then
    let (line,r) := split (· != '\n') cs
    return one [] "Comment" (c :: line ++ ['\n']) (r.drop 1)
  if top == .exporting then
    if c == '\n' then return one [] "Text" [c] cs
    if space c then
      let (v,r) := split space (c :: cs)
      if synthetic && r == ['\n'] then return one [] "Text" (v ++ r) []
      return one st "Text" v r
    return piece st "NameVariable" c cs (fun x => !isWS x)
  if bol prev && isWS c then
    let (p, r) := recipeLines xs true []
    return (r,[],bash p)
  if isWS c then return piece [] "Text" c cs isWS
  if sw "export" xs && isHead isWS (xs.drop 6) then
    let (ws,z) := split isWS (xs.drop 6)
    if (mkAssign z).isSome || ws.contains '\n' then return one [] "Keyword" ("export".toList ++ ws) z
    return one [.exporting] "Keyword" "export".toList (xs.drop 6)
  if let some (name,ws,op,r) := mkAssign xs then
    let (rhs,more) := split (· != '\n') r
    return (more.drop 1, [], [tok "NameVariable" name, tok "Text" ws, lit "Operator" op] ++ bash (rhs ++ ['\n']))
  if bol prev || !isWS c then
    let (targets,r) := split (fun x => x != ':' && x != '\n') xs
    if !targets.isEmpty && sw ":" r then
      let (colons,z) := split (· == ':') r
      return (z,[.deps],[tok "NameFunction" targets,tok "Operator" colons])
  if sw "$(" xs then return one [.var] "Keyword" "$(".toList (cs.drop 1)
  if c == '$' && isHead (hasC "@%<?*+|$") cs then return one [] "Keyword" (xs.take 2) (cs.drop 1)
  if c == '"' || c == '\'' then
    if let some (v,r) := upto [c] true cs [] then
      return one [] (if c == '"' then "LiteralStringDouble" else "LiteralStringSingle") (c :: v) r
  return one [] "Error" [c] cs

private def makefile (xs : Cs) :=
  let synthetic := !xs.isEmpty && xs.getLast? != some '\n'
  scan (mkStep synthetic) [] (if synthetic then xs ++ ['\n'] else xs)


private inductive Lu where
  | root | func | jump | label | str (q : Char)
  deriving BEq

private def luLong (cs : Cs) : Option (Cs × Cs) := do
  let (eqs,r) := split (· == '=') cs
  if !sw "[" r then none else
    let (v,z) ← upto (']' :: eqs ++ [']']) false (r.drop 1) []
    return ('[' :: eqs ++ '[' :: v, z)

private def luEscape (r : Cs) : Option (Cs × Cs) := do
  let c :: t := r | none
  if c == 'z' then return (c :: t.takeWhile isWS, t.dropWhile isWS)
  if hasC "abfnrtv\\'\"\n\r" c then return ([c],t)
  if c.isDigit then
    let d := (t.take 2).takeWhile Char.isDigit
    return (c :: d, t.drop d.length)
  if c == 'x' && (t.take 2).length == 2 && (t.take 2).all hex then
    return (c :: t.take 2, t.drop 2)
  if c == 'u' && sw "{" t then
    let (hs,z) := split hex (t.drop 1)
    if !hs.isEmpty && sw "}" z then return ([c,'{'] ++ hs ++ ['}'], z.drop 1)
  none

private def luStep : Rule Lu := fun prev st c cs => Id.run do
  if let .str q := st then
    let k := if q == '"' then "LiteralStringDouble" else "LiteralStringSingle"
    if c == q then return one .root k [c] cs
    if c == '\\' then
      if let some (v,r) := luEscape cs then return one st "LiteralStringEscape" (c :: v) r
      return one st "Error" [c] cs
    return piece st k c cs (fun x => x != '\\' && x != q)
  if isWS c then return piece st "Text" c cs isWS
  if c == '#' && sw "!" cs && prev.isNone then return piece st "CommentPreproc" c cs (· != '\n')
  if c == '-' && sw "-" cs then
    if sw "-[" cs then
      if let some (v,r) := luLong (cs.drop 2) then return one st "CommentMultiline" (['-','-'] ++ v) r
    return piece st "CommentSingle" c cs (· != '\n')
  if st == .func then
    if c == '(' then return one .root "Punctuation" [c] cs
    if uword c then
      let (v,r) := split uword (c :: cs)
      let (ws,z) := split isWS r
      if let x :: t := z then
        if hasC ".:" x then return (t,st,[tok "NameClass" v,tok "Text" ws,tok "Punctuation" [x]])
      return one .root "NameFunction" v r
    return one st "Error" [c] cs
  if st == .jump || st == .label then
    if st == .label && c == ':' && sw ":" cs then return one .root "Punctuation" [c,c] (cs.drop 1)
    if uword c then return piece (if st == .jump then .root else st) "NameLabel" c cs uword
    return one st "Error" [c] cs
  if c == ':' && sw ":" cs then return one .label "Punctuation" [c,c] (cs.drop 1)
  if c == '[' then
    if let some (v,r) := luLong cs then return one st "LiteralString" v r
  if c == '"' || c == '\'' then return one (.str c) (if c == '"' then "LiteralStringDouble" else "LiteralStringSingle") [c] cs
  if c == '0' && isHead (hasC "xX") cs then
    let (a,r) := split hex (cs.drop 1)
    let (b,z) := if sw "." r then ('.' :: (r.drop 1).takeWhile hex, (r.drop 1).dropWhile hex) else ([],r)
    let (e,rest) := exponent z "pP"
    return one st "LiteralNumberHex" ([c,cs.headD 'x'] ++ a ++ b ++ e) rest
  if c.isDigit || (c == '.' && isHead Char.isDigit cs) then
    let (n,r) := split Char.isDigit cs
    let (frac,z) := if c != '.' && sw "." r then
        ('.' :: (r.drop 1).takeWhile Char.isDigit, (r.drop 1).dropWhile Char.isDigit) else ([],r)
    let (e,z') := exponent z
    return one st (if c == '.' || !frac.isEmpty || !e.isEmpty then "LiteralNumberFloat" else "LiteralNumberInteger") (c :: n ++ frac ++ e) z'
  if c == '.' && sw "." cs then
    if sw ".." cs then return one st "Punctuation" [c,c,c] (cs.drop 2)
    return one st "Operator" [c,c] (cs.drop 1)
  if hasC "()[]{}.,;:" c then return one st "Punctuation" [c] cs
  if hasC "=+-*/%&#^|<>~" c then return one st "Operator" [c] cs
  if alpha c then
    let (v,r) := split word (c :: cs)
    let w := String.ofList v
    if w == "function" then return one .func "KeywordReserved" v r
    if w == "goto" then return one .jump "KeywordReserved" v r
    if member w "and or not" then return one st "OperatorWord" v r
    if member w "true false nil" then return one st "KeywordConstant" v r
    if w == "local" then return one st "KeywordDeclaration" v r
    if member w "break do else elseif end for if in repeat return then until while" then return one st "KeywordReserved" v r
    if sw "." r && isHead alpha (r.drop 1) then
      let (id',z) := split word (r.drop 1)
      return one st "Name" (v ++ '.' :: id') z
    return one st "Name" v r
  return one st "Error" [c] cs

private def luaCode (xs : Cs) := scan luStep .root xs


private def digitTail (p : Char → Bool) : Cs → Cs → Cs × Cs
  | [], acc => (acc.reverse, [])
  | c :: cs, acc =>
    if p c then digitTail p cs (c :: acc)
    else if c == '_' && isHead p cs then digitTail p cs (c :: acc)
    else (acc.reverse, c :: cs)

private def rubyWordKind (s : String) : Option String :=
  if member s "BEGIN END alias begin break case do else elsif end ensure for if in next redo rescue retry return super then undef unless until when while yield raise" then some "Keyword"
  else if member s "false nil true catch throw loop initialize new attr attr_reader attr_writer attr_accessor private protected public include extend module_function" then some "KeywordPseudo"
  else if member s "name id self abort at_exit autoload autoload? binding block_given? callcc caller chomp chomp! chop chop! exec exit exit! fork format gets global_variables gsub gsub! iterator? local_variables open p print printf proc putc puts rand readline readlines select set_trace_func sleep sprintf srand sub sub! syscall system test trace_var trap untrace_var warn methods module_eval class_eval instance_eval instance_of? is_a? kind_of? eql? equal? object_id send respond_to? inspect hash method display dup clone taint tainted? untaint frozen? to_s to_a public_methods private_methods protected_methods singleton_methods instance_variable_get instance_variable_set instance_variables instance_method method_missing __send__ __id__ const_get const_defined? const_missing fail lambda eval public_class_method private_class_method require load freeze Float Array Integer String class_variables const_set constants included_modules ancestors method_defined? instance_methods private_instance_methods public_instance_methods protected_instance_methods private_method_defined? public_method_defined? protected_method_defined?" then some "NameBuiltin"
  else if member s "__FILE__ __LINE__" then some "NameBuiltinPseudo"
  else if member s "and or not" then some "OperatorWord"
  else none

private def rubyOps := ["[]=","<=>","===","[]","==","=~","<=",">=","<<",">>","**","+@","-@","~@","<",">","&","^","|","+","-","*","/","%","~","\x60"]

private def rubyEsc (cs : Cs) : Option (Cs × Cs) := do
  let c :: r := cs | none
  if hasC "abefnrstv\\\"'#" c then return ([c],r)
  if oct c then
    let ds := (r.take 2).takeWhile oct
    return (c :: ds,r.drop ds.length)
  if c == 'x' && isHead hex r then
    let hs := (r.take 2).takeWhile hex
    return (c :: hs,r.drop hs.length)
  if hasC "CM" c && sw "-" r && !(r.drop 1).isEmpty then
    return (c :: r.take 2, r.drop 2)
  if c == 'c' && !r.isEmpty then return (c :: r.take 1, r.drop 1)
  none

private def rubyInterpVar (r : Cs) : Option (Cs × Cs) := do
  let c :: more := r | none
  if !hasC "$@" c then none else
    let (pre',t) := if c == '@' then takeHead (· == '@') more else ([],more)
    if !isHead alpha t then none else
      let (w,z) := split uword t
      return (c :: pre' ++ w,z)

private def rbMethod (s : Cs) : Option (Cs × Cs) := do
  if isHead alpha s then
    let (nm, z) := split uword s
    let (suff,r) := takeHead (hasC "!?") z
    return (nm ++ suff,r)
  let op ← rubyOps.find? (fun x => sw x s)
  return (op.toList,s.drop op.length)

private inductive RbFrame where
  | expr
  | str (op cl : Char) (depth : Nat) (kind : String) (interp escape flags : Bool)
private structure Rb where
  frames : List RbFrame := []
  operand : Bool := true

private def rbNumber (val expr : Rb) (k : String) (v r : Cs) : Step Rb :=
  let (ws,z) := split space r
  match z with
  | c :: tail => if hasC "/?" c then
      (tail,expr,[tok k v,tok "Text" ws,tok "Operator" [c]])
    else one val k v r
  | [] => one val k v r

private def rbStep : Rule Rb := fun prev st c cs => Id.run do
  let xs := c :: cs
  let pop : Rb := { st with frames := st.frames.drop 1, operand := false }
  let val : Rb := { st with operand := false }
  let expr : Rb := { st with operand := true }
  let pushStr := fun op cl k i e f => { st with frames := .str op cl 0 k i e f :: st.frames }
  if let some (.str op cl depth k interp escape flags) := st.frames.head? then
    if c == cl then
      if depth > 0 then return one {st with frames := .str op cl (depth-1) k interp escape flags :: st.frames.drop 1} k [c] cs
      let (fl,z) := if flags then split (hasC "mixounes") cs else ([],cs)
      return one pop k (c :: fl) z
    if c == op && op != cl then
      return one {st with frames := .str op cl (depth+1) k interp escape flags :: st.frames.drop 1} k [c] cs
    if c == '#' && interp then
      if sw "{" cs then return one {expr with frames := .expr :: st.frames} "LiteralStringInterpol" ['#','{'] (cs.drop 1)
      if let some (v,r) := rubyInterpVar cs then return one st "LiteralStringInterpol" (c :: v) r
    if c == '\\' then
      if escape then
        if let some (v,r) := rubyEsc cs then return one st "LiteralStringEscape" (c :: v) r
      if let h :: t := cs then return one st k [c,h] t
    return piece st k c cs (fun x => x != op && x != cl && x != '\\' && (!interp || x != '#'))
  if let some .expr := st.frames.head? then
    if c == '}' then return one pop "LiteralStringInterpol" [c] cs
    if c == '{' then return one {expr with frames := .expr :: st.frames} "LiteralStringInterpol" [c] cs
  if isWS c then
    let (v,r) := split isWS xs
    return one (if v.contains '\n' then expr else st) "Text" v r
  if c == '#' then
    return piece st (if prev.isNone && sw "!" cs then "CommentHashbang" else "CommentSingle") c cs (· != '\n')
  if bol prev && sw "__END__" xs then return one st "CommentPreproc" xs []
  if bol prev && sw "=begin" xs then
    if let some (v,r) := upto "\n=end".toList false xs [] then
      let (tail', z) := split (· != '\n') r
      return one st "CommentMultiline" (v ++ tail') z
  if c == '"' || c == '\x60' then
    let k := if c == '"' then "LiteralStringDouble" else "LiteralStringBacktick"
    return one (pushStr c c k true true false) k [c] cs
  if c == '\'' then
    if let some (v,r) := upto [c] true cs [] then return one val "LiteralStringSingle" (c :: v) r
    return one st "Error" [c] cs
  if c == '%' then
    let (tag,r) := takeHead (hasC "qQwWxsr") cs
    if let op :: more := r then
      if !uword op && !isWS op && op != '=' then
        let interp := !(tag.head?.any (hasC "qws"))
        let regex := tag == ['r']
        let cl := closer op
        if cl != op then
          let k := if regex then "LiteralStringRegex" else "LiteralStringOther"
          return one (pushStr op cl k interp (interp && !regex) regex) k (c :: tag ++ [op]) more
        if let some (v,z) := upto [op] true more [] then
          let (fl,t) := if regex then split (hasC "mixounes") z else ([],z)
          let k := if interp then "LiteralString" else "LiteralStringOther"
          return one val k (c :: tag ++ op :: v ++ fl) t
  if c == '/' && (st.operand || (prev.any isWS && isHead (fun x => !isWS x && x != '=') cs)) then
    return one (pushStr c c "LiteralStringRegex" true false true) "LiteralStringRegex" [c] cs
  if c == '<' && sw "<" cs && (prev.isNone || prev.any (fun x => !uword x)) then
    let (_,r) := takeHead (· == '-') (cs.drop 1)
    let (q,r) := takeHead (hasC "'\"\x60") r
    let (w,z) := split uword r
    if !w.isEmpty && q.isPrefixOf z then
      let (v,t) := split (· != '\n') xs
      let (nl,zz) := takeHead (· == '\n') t
      return one val "LiteralString" (v ++ nl) zz
  if c == '$' then
    if isHead uword cs then return piece val "NameVariableGlobal" c cs uword
    if isHead (hasC "~*$?!@/\\;,.=:<>\"&\x60'+^-") cs then return one val "NameVariableGlobal" (xs.take 2) (cs.drop 1)
    return one st "Error" [c] cs
  if c == '@' then
    let (at',r) := takeHead (· == '@') cs
    if isHead alpha r then
      let (v,z) := split uword r
      return one val (if at'.isEmpty then "NameVariableInstance" else "NameVariableClass") (c :: at' ++ v) z
    return one st "Error" (c :: at') r
  if c.isDigit then
    if c == '0' then
      for (tag,p,k) in [('x',hex,"LiteralNumberHex"),('b',(hasC "01"),"LiteralNumberBin")] do
        if cs.head? == some tag && isHead p (cs.drop 1) then
          let (v,r) := digitTail p (cs.drop 1) []
          return rbNumber val expr k ([c,tag] ++ v) r
      let (ds,r) := digitTail oct cs []
      if !ds.isEmpty then return rbNumber val expr "LiteralNumberOct" (c :: ds) r
    let (v,r) := digitTail Char.isDigit cs []
    if sw "e" r && isHead Char.isDigit (r.drop 1) then
      let (e,z) := digitTail Char.isDigit (r.drop 1) []
      return rbNumber val expr "LiteralNumberInteger" (c :: v ++ 'e' :: e) z
    return rbNumber val expr "LiteralNumberInteger" (c :: v) r
  if c == ':' then
    if sw ":" cs then return one expr "Operator" [c,c] (cs.drop 1)
    if let q :: r := cs then
      if q == '"' || q == '\'' then return one (pushStr q q "LiteralStringSymbol" (q == '"') (q == '"') false) "LiteralStringSymbol" [c,q] r
    let (ats,r) := split (· == '@') cs
    if isHead alpha r then
      let (v,z) := split uword r
      let (suf,t) := takeHead (hasC "?!") z
      return one val "LiteralStringSymbol" (c :: ats ++ v ++ suf) t
    if let some op := rubyOps.find? (fun x => sw x cs) then
      return one val "LiteralStringSymbol" (c :: op.toList) (cs.drop op.length)
    return one expr "Punctuation" [c] cs
  if c == '.' then
    if sw "." cs then
      let (v,t) := takeHead (· == '.') (cs.drop 1)
      return one expr "Operator" ([c,c] ++ v) t
    if isHead alpha cs then
      let (nm,r) := split uword cs
      let (suf,t) := takeHead (hasC "?!") r
      return (t,val,[tok "Operator" [c], tok "Name" (nm ++ suf)])
    return one expr "Operator" [c] cs
  if c == '?' then
    if let x :: r := cs then
      if x == '\\' then
        if let some (v,z) := rubyEsc r then return one val "LiteralStringChar" ([c,x] ++ v) z
      if !isWS x && !isHead uword r then return one val "LiteralStringChar" [c,x] r
    return one expr "Punctuation" [c] cs
  if alpha c then
    let (v,r) := split uword xs
    let w := String.ofList v
    if isHead isWS r && member w "class module def" then
      let (ws,z) := split isWS r
      let pref := [tok "Keyword" v,tok "Text" ws]
      if w == "class" then
        if isHead Char.isUpper z then
          let (nm,t) := split uword z
          return (t,val,pref ++ [tok "NameClass" nm])
        return (z,expr,pref)
      if w == "module" && isHead alpha z then
        let (nm,t) := split (fun x => uword x || x == ':') z
        return (t,val,pref ++ [tok "NameNamespace" nm])
      if w == "def" then
        if let some (nm,t) := rbMethod z then
          if sw "." t then
            if let some (part,zz) := rbMethod (t.drop 1) then
              return (zz,val,pref ++ [tok "NameClass" nm, lit "Operator" ".",tok "NameFunction" part])
          return (t,val,pref ++ [tok "NameFunction" nm])
        return (z,expr,pref)
    let (suf,z) := takeHead (hasC "?!") r
    if !suf.isEmpty then
      if let some k := rubyWordKind (String.ofList (v ++ suf)) then return one val k (v ++ suf) z
    if let some k := rubyWordKind w then
      return one (if k == "Keyword" || k == "OperatorWord" then expr else val) k v r
    if sw ":" r && !sw "::" r then
      return (r.drop 1,expr,[tok "LiteralStringSymbol" v,lit "Punctuation" ":"])
    let k := if c.isUpper && v.length > 1 then "NameConstant" else "Name"
    return one val k (v ++ suf) z
  if hasC "+-/*%=~!|&^<>[]" c then return one (if c == ']' then val else expr) "Operator" [c] cs
  if hasC "(){},;\\" c then return one (if hasC ")}" c then val else expr) "Punctuation" [c] cs
  return one st "Error" [c] cs

private def rubyCode (xs : Cs) := scan rbStep {} xs


private def phAlpha (c : Char) := alpha c || c.toNat >= 128
private def phName (c : Char) := uword c || c == '\\'
private def phKw (w : String) := member w "abstract and array as break case catch clone continue declare default die do echo else elseif empty enddeclare endfor endforeach endif endswitch endwhile eval exit extends false final finally for foreach global if implements include include_once interface list match namespace new null or parent print private protected public require require_once return static switch throw trait true try use var while xor yield this php_version php_os e_all e_error e_warning e_parse e_notice e_core_error e_core_warning e_compile_error e_compile_warning e_user_error e_user_warning e_user_notice e_strict"
private def phMagic (w : String) := member w "__construct __destruct __call __callstatic __get __set __isset __unset __sleep __wakeup __tostring __invoke __set_state __clone __debuginfo"

private def phHeredoc (xs : Cs) : Option (Cs × List Tok) := do
  if !sw "<<<" xs then none else
    let (q,r) := takeHead (hasC "'\"") (xs.drop 3)
    let (name,z) := split uword r
    if name.isEmpty || !(q ++ ['\n']).isPrefixOf z then none else
      let (v,t) ← upto ('\n' :: name) false (z.drop (q.length+1)) []
      let body := q ++ '\n' :: v.take (v.length-name.length)
      return (t,[tok "LiteralString" ("<<<".toList ++ q),tok "LiteralStringDelimiter" name,tok "LiteralString" body,tok "LiteralStringDelimiter" name])

private def phEsc (cs : Cs) : Option (Cs × Cs) := do
  let c :: r := cs | none
  if hasC "nrt\"$\\" c then return ([c],r)
  if oct c then
    let v := (r.take 2).takeWhile oct
    return (c :: v,r.drop v.length)
  if c.toLower == 'x' && isHead hex r then
    let v := (r.take 2).takeWhile hex
    return (c :: v,r.drop v.length)
  none

private inductive Ht where
  | body | tag (name : String) | value (name : String) | quoted (name : String) (q : Char)
  | comment | script | style
  deriving BEq
private inductive Ph where
  | code | dead | dbl | inside | dynamic | deco | args | html (h : Ht)
  deriving BEq
private structure PState where
  frames : List Ph
  htmlTail : Bool := false

private def hTag (c : Char) := uword c || hasC ".:-" c
private def hAttr (c : Char) := uword c || hasC ":-" c

private def htmlStep (h : Ht) (st : PState) (c : Char) (cs : Cs) : Step PState := Id.run do
  let xs := c :: cs
  let set := fun h' => {st with frames := .html h' :: st.frames.drop 1}
  if sw "<?" xs then
    let (p,z) := if (String.ofList ((cs.drop 1).take 3)).toLower == "php" then
      (xs.take 5, xs.drop 5) else (xs.take 2,xs.drop 2)
    return one {st with frames := .code :: st.frames, htmlTail := false} "CommentPreproc" p z
  match h with
  | .comment =>
    if sw "-->" xs then return one (set .body) "Comment" (xs.take 3) (xs.drop 3)
    return piece st "Comment" c cs (fun x => x != '-' && x != '<')
  | .quoted tag q =>
    if c == q then return one (set (.tag tag)) "LiteralString" [c] cs
    return piece st "LiteralString" c cs (fun x => x != q && x != '<')
  | .value tag =>
    if isWS c then return piece st "Text" c cs isWS
    if c == '"' || c == '\'' then return one (set (.quoted tag c)) "LiteralString" [c] cs
    if c != '>' && c != '<' then return piece (set (.tag tag)) "LiteralString" c cs (fun x => !isWS x && !hasC "><" x)
    return one st "Error" [c] cs
  | .tag tag =>
    if c == '/' && sw ">" cs then return one (set .body) "Punctuation" [c,'>'] (cs.drop 1)
    if c == '>' then
      return one (set (if tag == "script" then .script else if tag == "style" then .style else .body)) "Punctuation" [c] cs
    if isWS c then return piece st "Text" c cs isWS
    if hAttr c then
      let (v,r) := split hAttr xs
      let (ws,z) := split isWS r
      if sw "=" z then return (z.drop 1,set (.value tag),[tok "NameAttribute" (v ++ ws),lit "Operator" "="])
      return one st "NameAttribute" v r
    return one st "Error" [c] cs
  | .script | .style =>
    if !sw "</" xs then
      if isWS c then return piece st "Text" c cs isWS
      if c == '\'' || c == '"' then
        if let some (v,r) := upto [c] true cs [] then
          return one st (if c == '\'' then "LiteralStringSingle" else "LiteralStringDouble") (c :: v) r
      if alpha c then
        let (v,r) := split (fun x => word x || (h == .style && x == '-')) xs
        let w := String.ofList v
        let k := if h == .style then
            (if sw ":" (r.dropWhile isWS) then "Keyword" else if member w "red green blue black white none auto block bold" then "KeywordConstant" else "NameTag")
          else if member w "let var" then "KeywordDeclaration" else if w == "const" then "KeywordReserved"
          else if member w "if else function return for while new" then "Keyword"
          else if member w "true false null" then "KeywordConstant" else "NameOther"
        return one st k v r
      if c.isDigit then
        let (v,r) := split Char.isDigit xs
        if h == .style && isHead alpha r then
          return (r.dropWhile alpha,st,[tok "LiteralNumberInteger" v,tok "KeywordType" (r.takeWhile alpha)])
        return one st "LiteralNumberInteger" v r
      if h == .style && c == '.' && isHead alpha cs then
        return (cs.dropWhile hAttr,st,[lit "Punctuation" ".",tok "NameClass" (cs.takeWhile hAttr)])
      if h == .style && c == '#' && isHead hex cs then return piece st "LiteralNumberHex" c cs hex
      return one st (if hasC "(){}[],.;:" c then "Punctuation" else "Operator") [c] cs
  | .body => pure ()
  if sw "<!--" xs then return one (set .comment) "Comment" (xs.take 4) (xs.drop 4)
  if sw "<!" xs then
    let s := if sw "<![CDATA[" xs then "]]>" else ">"
    if let some (v,r) := upto s.toList false xs [] then return one st "CommentPreproc" v r
  if c == '<' then
    let (slash,r) := takeHead (· == '/') cs
    let (ws,z) := split isWS r
    let (v,t) := split hTag z
    if !v.isEmpty then
      let name := if slash.isEmpty then (String.ofList v).toLower else ""
      return (t,set (.tag name),[tok "Punctuation" (c :: slash),tok "Text" ws,tok "NameTag" v])
    return one st "Error" [c] cs
  if c == '&' then
    let (v,r) := split (fun x => !isWS x && !hasC ";<&" x) cs
    if !v.isEmpty && sw ";" r then return one st "NameEntity" (c :: v ++ [';']) (r.drop 1)
    return one st "Error" [c] cs
  return piece st "Text" c cs (fun x => !hasC "<&" x)

private def phStep (tpl synthetic : Bool) : Rule PState := fun _ st c cs => Id.run do
  let top := st.frames.headD .code
  let xs := c :: cs
  if synthetic && c == '\n' && cs.isEmpty && !st.htmlTail && top != .dead then return ([],st,[])
  let push := fun f => {st with frames := f :: st.frames}
  let pop := {st with frames := st.frames.drop 1}
  if let .html h := top then return htmlStep h st c cs
  if top == .dead then return one st "Error" xs []
  if top == .dbl then
    if c == '"' then return one pop "LiteralStringDouble" [c] cs
    if c == '\\' then
      if let some (v,r) := phEsc cs then return one st "LiteralStringEscape" (c :: v) r
    if c == '$' && sw "{" cs then
      if let some (v,r) := upto ['}'] false (cs.drop 1) [] then
        return (r,st,[tok "LiteralStringInterpol" ['$','{'],tok "NameVariable" (v.take (v.length-1)),lit "LiteralStringInterpol" "}"])
    if c == '$' && isHead phAlpha cs then
      let (id',z) := split uword cs
      if sw "->" z && isHead phAlpha (z.drop 2) then
        let (v,r) := split uword (z.drop 2)
        return one st "LiteralStringInterpol" (c :: id' ++ ['-','>'] ++ v) r
      if sw "[" z then
        let (v,r) := split (fun x => !isWS x && x != ']') (z.drop 1)
        if !v.isEmpty && sw "]" r then return one st "LiteralStringInterpol" (c :: id' ++ '[' :: v ++ [']']) (r.drop 1)
      return one st "LiteralStringInterpol" (c :: id') z
    if c == '{' && sw "$" cs then
      if tpl then
        if let some (v,r) := upto ['}'] false cs [] then
          return (r,st,[tok "LiteralStringInterpol" [c],tok "Text" (v.take (v.length-1)),lit "LiteralStringInterpol" "}"])
      return one (push .inside) "LiteralStringInterpol" [c] cs
    return piece st "LiteralStringDouble" c cs (fun x => !hasC "\\\"{$" x)
  if c == '}' && (top == .inside || top == .dynamic) then
    return one pop (if top == .inside then "LiteralStringInterpol" else "NameVariable") [c] cs
  if top == .deco then
    if phAlpha c || c == '\\' then return piece st "NameDecorator" c cs phName
    if c == '(' then return one (push .args) "Punctuation" [c] cs
    if c == ']' then return one pop "Punctuation" [c] cs
  if top == .args then
    if c == '(' then return one (push .args) "Punctuation" [c] cs
    if c == ')' then return one pop "Punctuation" [c] cs
  if sw "?>" xs then
    if tpl && !pop.frames.isEmpty then
      let rest := xs.drop 2
      let tailNL := !rest.isEmpty && (!synthetic || rest != ['\n'])
      return one {pop with htmlTail := tailNL} "CommentPreproc" (xs.take 2) rest
    return one (push .dead) "CommentPreproc" (xs.take 2) (xs.drop 2)
  if isWS c then return piece st "Text" c cs isWS
  if sw "#[" xs then return one (push .deco) "Punctuation" (xs.take 2) (cs.drop 1)
  if c == '#' || sw "//" xs then
    let (v,r) := split (· != '\n') xs
    let (nl,z) := takeHead (· == '\n') r
    return one st "CommentSingle" (v ++ nl) z
  if sw "/*" xs then
    if let some (v,r) := upto "*/".toList false (xs.drop 2) [] then
      let k := if sw "/**" xs && !sw "/**/" xs then "LiteralStringDoc" else "CommentMultiline"
      return one st k (['/','*'] ++ v) r
  if c == '"' then return one (push .dbl) "LiteralStringDouble" [c] cs
  if c == '\'' || c == '\x60' then
    if let some (v,r) := upto [c] true cs [] then
      return one st (if c == '\'' then "LiteralStringSingle" else "LiteralStringBacktick") (c :: v) r
    return one st "Error" [c] cs
  if c == '$' then
    let (signs,r) := split (· == '$') xs
    if sw "{" r then return one (push .dynamic) "NameVariable" (signs ++ ['{']) (r.drop 1)
    if isHead phAlpha r || sw "\\" r then
      let (v,z) := split phName r
      return one st "NameVariable" (signs ++ v) z
    return one st "Error" signs r
  if c == '<' then
    if let some (z,ts) := phHeredoc xs then return (z,st,ts)
  for op in ["?->","->","::"] do
    if sw op xs then
      let (ws,r) := split isWS (xs.drop op.length)
      if isHead phAlpha r then
        let (v,t) := split uword r
        return (t,st,[lit "Operator" op,tok "Text" ws,tok "NameAttribute" v])
  if c.isDigit then
    let (ds,r) := split Char.isDigit xs
    let (frac,z) := if sw "." r then
      ('.' :: (r.drop 1).takeWhile Char.isDigit, (r.drop 1).dropWhile Char.isDigit) else ([],r)
    let (e,t) := exponent z
    if !frac.isEmpty || !e.isEmpty then return one st "LiteralNumberFloat" (ds ++ frac ++ e) t
    if c == '0' then
      if isHead (hasC "xX") cs then
        let (v,r') := split (fun x => hex x || x == '_') (cs.drop 1)
        if !v.isEmpty then return one st "LiteralNumberHex" (xs.take 2 ++ v) r'
      let (pre',r') := takeHead (hasC "oO") cs
      let (v,r'') := split (fun x => oct x || x == '_') r'
      if !v.isEmpty then return one st "LiteralNumberOct" (c :: pre' ++ v) r''
    return piece st "LiteralNumberInteger" c cs (fun x => x.isDigit || x == '_')
  if phAlpha c || c == '\\' then
    let (v,r) := split uword xs
    let w := (String.ofList v).toLower
    if member w "function const class" && isHead isWS r then
      let (ws,z) := split isWS r
      let (amp,z) := if w == "function" then takeHead (· == '&') z else ([],z)
      let (ws',z) := split isWS z
      let pref := [tok "Keyword" v,tok "Text" ws,tok "Operator" amp,tok "Text" ws']
      if isHead phAlpha z || sw "\\" z then
        let (id',after) := split phName z
        let k := if w == "const" then "NameConstant" else if w == "class" then "NameClass"
          else if phMagic (String.ofList id').toLower then "NameFunctionMagic" else "NameFunction"
        return (after,st,pref ++ [tok k id'])
      return (z,st,pref)
    if w == "function" && sw "(" r then return one st "Keyword" v r
    if w == "class" && sw "()" r then return one st "Keyword" v r
    if phKw w then return one st "Keyword" v r
    if member w "__class__ __dir__ __file__ __function__ __line__ __method__ __namespace__ __trait__" then return one st "NameConstant" v r
    return piece st "NameOther" c cs phName
  if hasC "(){}[],;" c then return one st "Punctuation" [c] cs
  if hasC "+-*%=!./<>@~^|:&?" c then return piece st "Operator" c cs (hasC "+-*%=!./<>@~^|:&?")
  return one st "Error" [c] cs

private def phpCode (template : Bool) (xs : Cs) : List Tok :=
  let artificial := !xs.isEmpty && xs.getLast? != some '\n' && (!template || (String.ofList xs).contains "<?")
  let initial : PState := { frames := [if template then .html .body else .code] }
  scan (phStep template artificial) initial (if artificial then xs ++ ['\n'] else xs)


private inductive Pl where
  | root | var | subDecl
  deriving BEq

private def plKind (w : String) :=
  if member w "BEGIN END CHECK INIT continue do else elsif for foreach if last my new next no our package print redo require reset return unless until use while" then "Keyword"
  else if member w "and cmp eq ge gt le lt ne not or" then "OperatorWord"
  else if member w "abs accept alarm atan2 bind binmode bless caller chdir chmod chomp chop chown chr chroot close closedir connect cos crypt dbmclose dbmopen defined delete die dump each endgrent endhostent endnetent endprotoent endpwent endservent eof eval exec exists exit exp fcntl fileno flock fork format formline getc getgrgid getgrnam getgrent gethostbyaddr gethostbyname gethostent getlogin getnetbyaddr getnetbyname getnetent getpeername getpgrp getppid getpriority getprotobyname getprotobynumber getprotoent getpwent getpwnam getpwuid getservbyname getservbyport getservent getsockname getsockopt glob gmtime goto grep hex index int ioctl join keys kill lc lcfirst length link listen local localtime log lstat map mkdir msgctl msgget msgrcv msgsnd oct open opendir ord pack pipe pop pos printf prototype push quotemeta rand read readdir readline readlink readpipe recv ref rename reverse rewinddir rindex rmdir scalar seek seekdir select semctl semget semop send setgrent sethostent setnetent setpgrp setpriority setprotoent setpwent setservent setsockopt shift shmctl shmget shmread shmwrite shutdown sin sleep socket socketpair sort splice split sprintf sqrt srand stat study substr symlink syscall sysopen sysread sysseek system syswrite tell telldir tie tied time times tr truncate uc ucfirst umask undef unlink unpack unshift untie utime values vec wait waitpid wantarray warn write" then "NameBuiltin"
  else if member w "STDIN STDOUT STDERR __DATA__" then "NameBuiltinPseudo"
  else "Name"

private def plName (c : Char) := uword c || c == ':'

private def plScopeSize (cs : Cs) : Nat :=
  let w := String.ofList cs
  if w.contains "::" then cs.length - ((w.splitOn "::").getLastD "").length else 0

private def plRegex (pref : String) (xs : Cs) : Option (Cs × Cs) := do
  let op :: more := xs | none
  if !hasC "/!@%{[(<" op then none else
    let cl := closer op
    let (v,r) ← upto [cl] true more []
    if pref.isEmpty && v.contains '\n' then none else
      let (v2,z) ← if pref == "s" then
          if op == cl then upto [cl] true r []
          else do
            let (ws,t) := split isWS r
            let x :: rr := t | none
            if !hasC "/!@%{[(<" x then none else
              let (vv,zz) ← upto [closer x] true rr []
              return (ws ++ x :: vv,zz)
        else some ([],r)
      let (flags,rest) := split (hasC (if pref == "s" then "egimsxo" else "cgimsxo")) z
      return (pref.toList ++ op :: v ++ v2 ++ flags,rest)

private def plHeredoc (xs : Cs) : Option (Cs × List Tok) := do
  let (q,r) := takeHead (hasC "'\"\x60") (xs.drop 2)
  let (name,z) := split uword r
  if name.isEmpty || !q.isPrefixOf z then none else
    let (semi,t) := takeHead (· == ';') (z.drop q.length)
    if !sw "\n" t then none else
      let (v,zz) ← upto ('\n' :: name) false (t.drop 1) []
      let body := q ++ semi ++ '\n' :: v.take (v.length-name.length)
      return (zz,[tok "LiteralString" ("<<".toList ++ q),tok "LiteralStringDelimiter" name,tok "LiteralString" body,tok "LiteralStringDelimiter" name])

private def plGlobal (cs : Cs) : Option (Cs × Cs) := do
  let c :: r := cs | none
  if c == '^' && isHead Char.isUpper r then return (['$',c] ++ r.take 1,r.drop 1)
  if hasC "!@%&.,|\\/+=~[\x5d;\"'\x60*($-<>^" c && !isHead uword r then return (['$',c],r)
  none

private def plStep : Rule Pl := fun prev st c cs => Id.run do
  let xs := c :: cs
  if isWS c then return piece st "Text" c cs isWS
  if st == .subDecl then
    if uword c then return piece st "NameFunction" c cs uword
    if c == '(' then
      let (proto,r) := split (hasC "\\$@%&*") cs
      if sw ")" r then return one st "Punctuation" (c :: proto ++ [')']) (r.drop 1)
    if c == ';' || c == '{' then return one .root "Punctuation" [c] cs
    let (v,r) := split (fun x => x != '{' && x != '\n') xs
    if sw "{" r then return one .root "Punctuation" (v ++ ['{']) (r.drop 1)
    return one st "Error" [c] cs
  if st == .var then
    if plName c then
      let (nm,r) := split plName xs
      let scopeLen := plScopeSize nm
      if scopeLen > 0 then return one st "NameNamespace" (nm.take scopeLen) (xs.drop scopeLen)
      return one .root "NameVariable" nm r
    if hasC "{[(),;)}\x5d" c && c != '(' then return one .root "Punctuation" [c] cs
    return one st "Error" [c] cs
  if c == '#' then return piece st (if prev.isNone && sw "!" cs then "CommentHashbang" else "CommentSingle") c cs (· != '\n')
  if bol prev && c == '=' && isHead alpha cs then
    if let some (v,r) := upto "\n=cut".toList false cs [] then return one st "CommentMultiline" (c :: v) r
  if sw "__END__" xs then return one st "CommentPreproc" xs []
  if c == '"' || c == '\'' || c == '\x60' then
    if let some (v,r) := upto [c] true cs [] then return one st (if c == '\x60' then "LiteralStringBacktick" else "LiteralString") (c :: v) r
    return one st "Error" [c] cs
  if c == '$' then
    if let some (v,r) := plGlobal cs then return one st "NameVariableGlobal" v r
  if hasC "$@%" c then
    return piece .var "NameVariable" c cs (hasC "$@%#")
  if c == '<' then
    if sw "<" cs then
      if let some (r,ts) := plHeredoc xs then return (r,st,ts)
    let (v,r) := split (fun x => !isWS x && x != '>') cs
    if !v.isEmpty && sw ">" r then return one st "LiteralStringRegex" (c :: v ++ ['>']) (r.drop 1)
  if sw "=~" xs then
    let (ws,r) := split isWS (cs.drop 1)
    if sw "/" r then
      if let some (v,z) := plRegex "" r then return (z,st,[lit "Operator" "=~",tok "LiteralStringRegex" (ws ++ v)])
  if c == '/' then
    if let some (v,z) := plRegex "" xs then return one st "LiteralStringRegex" v z
  if sw ".." xs then
    let (more,r) := takeHead (· == '.') (cs.drop 1)
    return one st "Operator" ([c,c] ++ more) r
  if c == '0' then
    for (tag,p,k) in [('x',hex,"LiteralNumberHex"),('b',(hasC "01"),"LiteralNumberBin")] do
      if cs.head? == some tag && isHead p (cs.drop 1) then
        let (v,r) := digitTail p (cs.drop 1) []
        return one st k ([c,tag] ++ v) r
    let (v,r) := digitTail oct cs []
    if !v.isEmpty then return one st "LiteralNumberOct" (c :: v) r
  if c.isDigit || c == '_' || (c == '.' && isHead Char.isDigit cs) then
    let dig := fun (x : Char) => x.isDigit || x == '_'
    let (n,r) := split dig xs
    let (frac,z) := if sw "." r && isHead Char.isDigit (r.drop 1) then
        ('.' :: (r.drop 1).takeWhile dig,(r.drop 1).dropWhile dig) else ([],r)
    let (e,t) := exponent z
    if !frac.isEmpty || !e.isEmpty then
      let (e',t') := if e.isEmpty then ([],t) else split dig t
      return one st "LiteralNumberFloat" (n ++ frac ++ e ++ e') t'
    if c.isDigit then
      let (v,r') := digitTail Char.isDigit cs []
      return one st "LiteralNumberInteger" (c :: v) r'
  if alpha c then
    let (v,r) := split uword xs
    let w := String.ofList v
    if member w "m s" then
      if let some (v',z) := plRegex w r then return one st "LiteralStringRegex" v' z
    if member w "q qq qw qx qr" then
      if let op :: more := r then
        let cl := closer op
        if !uword op then
          if cl != op then
            if let some (v',z) := balance op cl more 0 [] then return one st "LiteralStringOther" (v ++ op :: v') z
            return one st "LiteralStringOther" xs []
          if let some (v',z) := upto [cl] false more [] then return one st "LiteralStringOther" (v ++ op :: v') z
    if w == "sub" && isHead isWS r then return one .subDecl "Keyword" v r
    if member w "package use require no" && isHead isWS r then
      let (ws,z) := split isWS r
      if isHead alpha z then
        let (nm,t) := split plName z
        return (t,st,[tok "Keyword" v,tok "Text" ws,tok "NameNamespace" nm])
    let k := plKind w
    if k != "Name" then return one st k v r
    let (nm,r') := split plName xs
    if sw "->" (r'.dropWhile isWS) then return one st "NameNamespace" nm r'
    let scopeLen := plScopeSize nm
    if scopeLen > 0 then return one st "NameNamespace" (nm.take scopeLen) (xs.drop scopeLen)
    return one st "Name" nm r'
  if sw "::" xs then return one st "Operator" [c,c] (cs.drop 1)
  if hasC "()[]{};,:?" c then return one st "Punctuation" [c] cs
  if hasC "+-*.=~/!<>|&^\\" c then return one st "Operator" [c] cs
  return one st "Error" [c] cs

private def perlCode (xs : Cs) := scan plStep .root xs


private def sessionPrompt (s : Cs) : Cs × Cs := Id.run do
  if isHead (hasC "$#>%") s then return (s.take 1,s.drop 1)
  if sw "[" s then
    let (v,z) := split (fun x => x != ']' && x != '\n') s
    if v.contains '@' && sw "]" z && isHead (hasC "$#>%") (z.drop 1) then
      return (v ++ z.take 2,z.drop 2)
  return ([],s)

private def sessionStep : Rule Unit := fun _ st c cs => Id.run do
  let (p,r) := sessionPrompt (c :: cs)
  if p.isEmpty then
    if c == '\n' then return one st "Error" [c] cs
    let (out,z) := split (· != '\n') (c :: cs)
    return one st "GenericOutput" (out ++ ['\n']) (z.drop 1)
  let (leading,r) := split isWS r
  let (command,z) := split (· != '\n') r
  let v := leading ++ command ++ (if command.isEmpty then [] else ['\n'])
  return (z.drop 1,st,tok "GenericPrompt" p :: bash v)

private def shellSession (s : Cs) :=
  scan sessionStep () (if s.isEmpty || s.getLast? == some '\n' then s else s ++ ['\n'])

inductive Family where
  | shell | dockerfile | make | lua | ruby | php | phtml | perl | session
  deriving BEq, Repr

def family? (lang : String) : Option Family :=
  let key := lang.toLower
  if member key "bash sh ksh zsh shell" then some .shell
  else if member key "docker dockerfile containerfile" then some .dockerfile
  else if member key "make makefile mf bsdmake" then some .make
  else if key == "lua" then some .lua
  else if member key "rb ruby duby" then some .ruby
  else if member key "php php3 php4 php5" then some .php
  else if key == "phtml" then some .phtml
  else if member key "perl pl" then some .perl
  else if member key "bash-session shell-session console" || key == "bash session" then some .session
  else none

private def tokenize (xs : Cs) : Family → List Tok
  | .shell => bash xs
  | .dockerfile => docker xs
  | .make => makefile xs
  | .lua => luaCode xs
  | .ruby => rubyCode xs
  | .php => phpCode false xs
  | .phtml => phpCode true xs
  | .perl => perlCode xs
  | .session => shellSession xs

/-- The caller normalizes newlines and coalesces adjacent tokens. -/
def lex (lang src : String) : Option (List Tok) :=
  (family? lang).map (tokenize src.toList)

theorem lex_same_family {a b : String} (h : family? a = family? b) (src : String) :
    lex a src = lex b src := congrArg (Option.map (tokenize src.toList)) h

theorem lex_isSome (lang src : String) : (lex lang src).isSome = (family? lang).isSome := by
  unfold lex
  cases family? lang <;> rfl

end Chrom.Scripts

