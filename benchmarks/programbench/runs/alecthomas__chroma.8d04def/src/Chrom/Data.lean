import Chrom.Types
namespace Chrom.Data

open Chrom.Types
private abbrev Chars := List Char
private abbrev Pieces := List (String × Nat)
private abbrev Step (σ : Type) := Chars → σ → σ × Pieces

private def head (xs : Chars) := xs.headD '\x00'
private def atC (xs : Chars) (i : Nat) := head (xs.drop i)
private def sw (xs : Chars) (s : String) := s.toList.isPrefixOf xs
private def inS (s : String) (c : Char) := s.toList.contains c
private def ws (c : Char) := c.isWhitespace || c == '\x0b' || c == '\x0c' || c.toNat == 0x85 || c.toNat == 0xa0 ||
  c.toNat == 0x1680 || (c.toNat >= 0x2000 && c.toNat <= 0x200a) || c.toNat == 0x2028 ||
  c.toNat == 0x2029 || c.toNat == 0x202f || c.toNat == 0x205f || c.toNat == 0x3000
private def horiz (c : Char) := c == ' ' || c == '\t'
private def digit (c : Char) := c.isDigit
private def word (c : Char) := c.isAlphanum || c == '_'
private def unicodeWord (c : Char) :=
  word c || (c.toNat >= 0xc0 && c.toNat < 0x2000) || (c.toNat >= 0x3040 && c.toNat <= 0xd7ff)
private def hex (c : Char) := digit c || inS "abcdefABCDEF" c
private def nWhile (p : Char → Bool) (xs : Chars) := (xs.takeWhile p).length
private def nLine (xs : Chars) := nWhile (· != '\n') xs
private def nLineNL (xs : Chars) :=
  let n := nLine xs
  if atC xs n == '\n' then n+1 else n
private def front (xs : Chars) (n : Nat) := String.ofList (xs.take n)
private def one (s : σ) (k : String) (n : Nat) : σ × Pieces := (s, [(k,n)])
private def emitParts : Pieces → Chars → List Tok → Chars × List Tok
  | [], xs, acc => (xs, acc)
  | (_,0)::ps, xs, acc => emitParts ps xs acc
  | (k,n+1)::ps, xs, acc =>
    emitParts ps (xs.drop (n+1)) (⟨k, String.ofList (xs.take (n+1))⟩::acc)
private def runAux (f : Step σ) : Nat → Chars → σ → List Tok → List Tok
  | 0, xs, _, acc => if xs.isEmpty then acc.reverse else (⟨"Error", String.ofList xs⟩::acc).reverse
  | _+1, [], _, acc => acc.reverse
  | fuel+1, x::xs, state, acc =>
    let (state', parts) := f (x::xs) state
    let (rest, out) := emitParts parts (x::xs) acc
    runAux f fuel rest state' out
private def scan (f : Step σ) (init : σ) (xs : Chars) :=
  runAux f xs.length xs init []

-- Length of a span through its closing delimiter (0 denotes no match).
private def throughAux (mark : Chars) (esc oneLine : Bool) : Chars → Nat → Nat
  | [], _ => 0
  | c::cs, n =>
    if mark.isPrefixOf (c::cs) then n + mark.length
    else if oneLine && c == '\n' then 0
    else if esc && c == '\\' then
      match cs with
      | [] => 0
      | d::ds => if oneLine && d == '\n' then 0 else throughAux mark esc oneLine ds (n+2)
    else throughAux mark esc oneLine cs (n+1)
private def through (xs : Chars) (start : Nat) (mark : String) (esc oneLine : Bool := false) :=
  throughAux mark.toList esc oneLine (xs.drop start) start
private def quoted (xs : Chars) (esc := true) (oneLine := false) :=
  through xs 1 (String.singleton (head xs)) esc oneLine

private def constLen (xs : Chars) (words : List String) : Nat :=
  match words.find? (fun w => sw xs w && !unicodeWord (atC xs w.length)) with
  | none => 0
  | some w => w.length

private def takeDigits (xs : Chars) (i : Nat) := i + nWhile digit (xs.drop i)
private def fracEnd (xs : Chars) (i : Nat) :=
  if atC xs i == '.' && digit (atC xs (i+1)) then takeDigits xs (i+1) else i
private def expEnd (xs : Chars) (i : Nat) :=
  if inS "eE" (atC xs i) then
    let j := if inS "+-" (atC xs (i+1)) then i+2 else i+1
    if digit (atC xs j) then takeDigits xs j else i
  else i

private inductive JState | root | key | value | arr deriving BEq
private def jsonStep : Step (List JState) := fun xs stack =>
  let c := head xs
  let st := stack.headD .root
  let ret := one stack
  if ws c then ret "Text" (nWhile ws xs)
  else if sw xs "//" && atC xs (nLine xs) == '\n' then ret "CommentSingle" (nLine xs + 1)
  else if c == '}' && (st == .key || st == .value) || c == ']' && st == .arr then
    one stack.tail "Punctuation" 1
  else if c == '"' && quoted xs > 0 then
    if st == .key then one (.value::stack.tail) "NameTag" (quoted xs)
    else ret "LiteralStringDouble" (quoted xs)
  else if st == .key then ret "Error" 1
  else if c == '{' then one (.key::stack) "Punctuation" 1
  else if c == '[' then one (.arr::stack) "Punctuation" 1
  else if c == ',' && st == .value then one (.key::stack.tail) "Punctuation" 1
  else if c == ',' && st == .arr || c == ':' && st == .value then ret "Punctuation" 1
  else if digit c || (c == '-' && digit (atC xs 1)) then
    let s := if c == '-' then 1 else 0
    let j := if atC xs s == '0' then s+1 else takeDigits xs s
    let k := expEnd xs (fracEnd xs j)
    ret (if k == j then "LiteralNumberInteger" else "LiteralNumberFloat") k
  else
    let n := constLen xs ["true","false","null"]
    if n > 0 then ret "KeywordConstant" n else ret "Error" 1

private def csvStep : Step Bool := fun xs inside =>
  let c := head xs
  if inside then
    if sw xs "\"\"" then one true "LiteralStringEscape" 2
    else if c == '"' then one false "LiteralStringDouble" 1
    else one true "LiteralStringDouble" (nWhile (· != '"') xs)
  else if c == '"' then one true "LiteralStringDouble" 1
  else if inS ",\n" c then one false "Punctuation" (nWhile (inS ",\n") xs)
  else one false "LiteralString" (nWhile (fun d => ! inS ",\n" d) xs)

private def diffRange (xs : Chars) (i : Nat) :=
  let j := takeDigits xs i
  if atC xs j == ',' && digit (atC xs (j+1)) then takeDigits xs (j+1) else j
private def diffKind (xs : Chars) :=
  let c := head xs
  let j := diffRange xs 0
  if sw xs "diff" || sw xs "index" || sw xs "Index" || c == '=' then "GenericHeading"
  else if c == '@' || (j > 0 && inS "acd" (atC xs j) && digit (atC xs (j+1)) &&
      atC xs (diffRange xs (j+1)) == '\n') then "GenericSubheading"
  else if c == '!' || sw xs "---\n" then "GenericStrong"
  else if inS "+>" c then "GenericInserted"
  else if inS "-<" c then "GenericDeleted" else "Text"
private def withNL (xs : Chars) := if xs.isEmpty || xs.getLast? == some '\n' then xs else xs ++ ['\n']
private def diffLex (xs : Chars) :=
  scan (fun ys u => one u (diffKind ys) (nLineNL ys)) () xs

private def iniValAux : Chars → Nat → Nat
  | [], n => n
  | '\n'::rest, n => if horiz (head rest) then iniValAux rest (n+1) else n
  | _::rest, n => iniValAux rest (n+1)
private def iniStep : Step Unit := fun xs u =>
  let c := head xs
  let ret := one u
  if ws c then ret "Text" (nWhile ws xs)
  else if inS ";#" c then ret "CommentSingle" (nLine xs)
  else
    let line := xs.takeWhile (· != '\n')
    if c == '[' && line.getLast? == some ']' then ret "Keyword" line.length
    else
      let pre := line.takeWhile (· != '=')
      if pre.length == line.length then ret "NameAttribute" pre.length
      else
        let sp := nWhile horiz pre.reverse
        let j := pre.length+1
        let pad := nWhile horiz (xs.drop j)
        let n := iniValAux (xs.drop (j+pad)) 0
        (u, [("NameAttribute",pre.length-sp),("Text",sp),("Operator",1),("Text",pad),("LiteralString",n)])

private def dUnderAux : Chars → Nat → Nat
  | [], n => n
  | '_'::c::cs, n => if digit c then dUnderAux cs (n+2) else n
  | c::cs, n => if digit c then dUnderAux cs (n+1) else n
private def dateFmt : Chars → Chars → Bool
  | [], _ => true
  | _::_, [] => false
  | f::fs, x::xs => (if f == '#' then digit x else f == x) && dateFmt fs xs
private def tomlStep : Step Unit := fun xs u =>
  let c := head xs
  let ret := one u
  if ws c then ret "Text" (nWhile ws xs)
  else if c == '#' then ret "Comment" (nLine xs)
  else if inS "'\"" c then
    let q := String.singleton c
    let tri := q ++ q ++ q
    let n := if sw xs tri then through xs 3 tri true false else 0
    let k := if n > 0 then n else quoted xs true false
    if k > 0 then ret (if c == '"' then "LiteralStringDouble" else "LiteralStringSingle") k
    else ret "Error" 1
  else if inS ".,[]{}=" c then ret "Punctuation" 1
  else if dateFmt "####-##-##T##:##:##Z".toList xs then ret "LiteralDate" 20
  else if dateFmt "####-##-##T##:##:##".toList xs && inS "+-" (atC xs 19) &&
      dateFmt "##:##".toList (xs.drop 20) then ret "LiteralDate" 25
  else if digit c || (inS "-+" c && digit (atC xs 1)) then
    let s := if digit c then 0 else 1
    let n := dUnderAux (xs.drop s) s
    if atC xs n == '.' && digit (atC xs (n+1)) then
      ret "LiteralNumberFloat" (takeDigits xs (n+1))
    else ret "LiteralNumberInteger" n
  else if constLen xs ["true","false"] > 0 then ret "KeywordConstant" (constLen xs ["true","false"])
  else if word c || c == '-' then ret "NameOther" (nWhile (fun d => word d || d == '-') xs)
  else ret "Error" 1


-- YAML's plain scalar consumes the rest of its line up to " #";
-- quoted strings and indentation-sensitive block scalars can cross lines.
private def keySplit : Chars → Nat → Nat → Nat
  | [], _, acc => acc
  | c::cs, i, acc =>
    if inS "\n{\"" c then acc
    else keySplit cs (i+1) (if c == ':' && inS " \n" (head cs) then i else acc)
private def dQuoteKey : Chars → Nat → Nat → Nat
  | [], _, acc => acc
  | c::cs, i, acc =>
    if c == '\n' then acc
    else dQuoteKey cs (i+1) (if c == '"' && sw cs ": " then i+3 else acc)
private def plainLen : Chars → Nat → Nat
  | [], i => i
  | c::cs, i =>
    if c == '\n' || (c == ' ' && head cs == '#') then i else plainLen cs (i+1)

-- Scan all the scalar's indented lines, omitting blank lines at its end.
private def scalarLines (indent : Nat) : Chars → Nat → Nat → Nat
  | [], _, last => last
  | c::cs, i, last =>
    if c == '\n' then
      let spaces := nWhile (· == ' ') cs
      if spaces >= indent || head cs == '\n' then scalarLines indent cs (i+1) last
      else last
    else scalarLines indent cs (i+1) (i+1)

private def yamlNum (xs : Chars) (prevWord : Bool) :=
  let c := head xs
  let s := if inS "+-" c then 1 else 0
  let bin := sw xs "0o"
  let radix := bin || sw xs "0x"
  if prevWord == word c then 0
  else if radix then
    let n := 2 + nWhile (if bin then fun d => d >= '0' && d <= '7'
      else fun d => digit d || inS "abcdef" d) (xs.drop 2)
    if n > 2 && !word (atC xs n) then n else 0
  else
    let a := takeDigits xs s
    let b := if atC xs a == '.' then takeDigits xs (a+1) else a
    let k := if atC xs b == 'e' then expEnd xs b else b
    if k > s && (digit (atC xs (k-1)) != word (atC xs k)) then k
    else if b > a && atC xs a == '.' && word (atC xs (a+1)) && a > s then a+1
    else if a > s && !word (atC xs a) then a else 0

private def yamlConsts := ["null","y","Y","yes","Yes","YES","n","N","no","No","NO",
  "true","True","TRUE","false","False","FALSE","on","On","ON","off","Off","OFF"]
private def yamlDate (xs : Chars) :=
  if dateFmt "####-##-##".toList xs then
    if inS "T " (atC xs 10) && dateFmt "##:##:##".toList (xs.drop 11) then
      let n := fracEnd xs 19
      if atC xs n == 'Z' then n+1 else n
    else 10
  else 0
private def yamlStep : Step (Bool × Bool) := fun xs (bol,pw) =>
  let c := head xs
  let st := fun n => let ch := atC xs (n-1); (ch == '\n',word ch)
  let ret := fun k n => one (st n) k n
  if ws c then ret "TextWhitespace" (nWhile ws xs)
  else if bol && (sw xs "---" || sw xs "...") then ret "NameNamespace" 3
  else if c == '#' then ret "Comment" (nLine xs)
  else if sw xs "- " then ret "Text" 2
  else if (inS "*&" c && !ws (atC xs 1) && xs.tail != []) ||
      (sw xs "!!" && !ws (atC xs 2) && ! (xs.drop 2).isEmpty) then
    ret "CommentPreproc" (nWhile (fun d => !ws d) xs)
  else if c == '"' && dQuoteKey xs 0 0 > 0 then ret "NameTag" (dQuoteKey xs 0 0)
  else if keySplit xs 0 0 > 0 then
    let n := keySplit xs 0 0
    (st (n+1), [("NameTag",n),("Punctuation",1)])
  else if inS "'\"" c && quoted xs > 0 then
    ret (if c == '"' then "LiteralStringDouble" else "LiteralStringSingle") (quoted xs)
  else if inS "?:[]," c then ret "Punctuation" 1
  else if inS "|>" c && (let n := if inS "+-" (atC xs 1) then 2 else 1
      atC xs n == '\n' && atC xs (n+1) == ' ') then
    let n := if inS "+-" (atC xs 1) then 2 else 1
    let indent := nWhile (· == ' ') (xs.drop (n+1))
    let k := scalarLines indent (xs.drop n) 0 0
    (st (n+k), [("Punctuation",n),("LiteralStringDoc",k)])
  else if digit c && yamlDate xs > 0 then ret "LiteralDate" (yamlDate xs)
  else if constLen xs yamlConsts > 0 then ret "KeywordConstant" (constLen xs yamlConsts)
  else if (digit c || inS ".+-" c) && yamlNum xs pw > 0 then ret "LiteralNumber" (yamlNum xs pw)
  else if inS "-{}@!&*" c then ret "Text" 1
  else ret "Literal" (plainLen xs 0)

private def wordssql : List (String × List String) := [
  ("Keyword", "select insert update delete create drop alter truncate rename from where into values default on do nothing table index view trigger schema database function procedure user transaction unique primary foreign key references constraint check not null true false unknown and or as is in exists some any all like ilike between case when then else end distinct group by order asc desc having with recursive union intersect except limit offset fetch first last next rows row only current join inner left right outer full cross natural lateral using set cast collate nullif if count sum min max avg declare begin commit rollback grant revoke privileges cascade restrict replace column add precision nchar clob timestamp zone year month day minute second identity current_timestamp current_date current_time lower upper length substring trim abs convert extract comment session system version public localtimestamp without at local national open close cursor for until elsif goto return returns language sql exception exec execute prepare deallocate read write committed isolation level lock share exclusive temporary explain analyze vacuum show describe authorization escape match deferrable initially deferred immediate generated isnull go output source ignore force grouping rollup cube sets no reset connect start load data copy stdin stdout delimiter bit_length char_length character_length mod position overlay translate both leading trailing names deterministic constraints session_user current_user system_user schema_name table_name result locator before after instead of each whenever domain role owner unnest object type out inout input off c g size scope map class work state location get final option sqlstate sqlcode statement localtime".splitOn " "),
  ("NameBuiltin", "int integer smallint bigint serial float real decimal numeric dec number boolean bit char character binary varchar text blob date interval array varying int8".splitOn " ")]
private def wordsmysql : List (String × List String) := [
  ("Keyword", "select insert update delete create drop alter rename from where into values default on table index trigger schema database procedure user unique primary foreign key references constraint check not and or as is in exists all like between case when then else distinct group by order asc desc having with union limit fetch join inner left right outer cross natural using collate if while declare grant revoke privileges cascade restrict replace column add precision character binary interval unsigned current_timestamp current_date current_time convert varying localtimestamp cursor for loop repeat elseif return sql read write lock explain analyze show use describe match databases keys ignore force straight_join delayed high_priority sql_calc_found_rows unlock release load mod both leading trailing deterministic current_user regexp rlike div xor separator before each int2 int4 int8 float4 float8 dual out inout condition option sqlstate localtime".splitOn " "),
  ("NameConstant", "null true false".splitOn " "),
  ("KeywordType", "set int integer smallint tinyint bigint float double real decimal numeric dec bool bit char varbinary varchar text blob mediumblob mediumtext longtext tinytext date time datetime timestamp year enum".splitOn " "),
  ("KeywordPseudo", "auto_increment engine charset tables".splitOn " ")]
private def wordspostgres : List (String × List String) := [
  ("Keyword", "select insert update delete create drop alter truncate rename from where into values default returning on do nothing table index view trigger schema database function procedure event user transaction unique primary foreign key references constraint check not null true false unknown and or as is in exists some any all like ilike between case when then else end distinct group by order asc desc having with recursive union intersect except limit offset fetch first last next rows row only over partition range window current join inner left right outer full cross natural lateral using set nulls cast collate coalesce nullif if declare begin commit rollback savepoint grant revoke privileges cascade restrict replace column add float dec binary nchar zone year month day hour minute second array enum identity current_timestamp current_date current_time substring trim extract greatest least password name comment session system version varying localtimestamp without at local national close cursor for until returns language execute prepare deallocate read write committed isolation level lock share exclusive temporary temp materialized explain analyze vacuum show authorization escape match deferrable initially deferred immediate always isnull tables force within filter unbounded preceding following no action sequence reset start release load data copy stdin stdout csv header delimiter position overlay both leading trailing names constraints session_user current_user current_schema before after instead of each domain family role owner inline object type out inout input off value label comments attribute class work location option statement localtime".splitOn " "),
  ("NameBuiltin", "int integer smallint bigint serial smallserial bigserial real decimal numeric bool boolean bit varbit char character varchar text date time timestamp timestamptz interval json jsonb xml uuid bytea money int2 int4 int8 float4 float8 path".splitOn " ")]
private def wordsplpgsql : List (String × List String) := [
  ("Keyword", "select insert update delete create drop alter truncate rename from where into values default returning on do nothing table index view trigger schema database function procedure event user transaction unique primary foreign key references constraint check not null true false unknown and or as is in exists some any all like ilike between case when then else end distinct group by order asc desc having with recursive union intersect except limit offset fetch first last next rows row only over partition range window current join inner left right outer full cross natural lateral using set nulls cast collate coalesce nullif if while declare begin commit rollback savepoint grant revoke privileges cascade restrict replace column add float dec binary nchar zone year month day hour minute second array enum identity current_timestamp current_date current_time substring trim extract greatest least password name comment session system version varying localtimestamp without at local national open close cursor for loop foreach until elsif return returns language exception raise execute prepare deallocate read write committed isolation level lock share exclusive temporary temp materialized explain analyze vacuum show authorization escape match deferrable initially deferred immediate always isnull tables force within filter unbounded preceding following no action sequence reset start release load data copy stdin stdout csv header delimiter position overlay both leading trailing names constraints session_user current_user current_schema before after instead of each domain family role owner inline object type out inout input off value label comments attribute class work location get option sqlstate statement localtime".splitOn " "),
  ("NameBuiltin", "int integer smallint bigint serial smallserial bigserial real decimal numeric bool boolean bit varbit char character varchar text date time timestamp timestamptz interval json jsonb xml uuid bytea money int2 int4 int8 float4 float8 path".splitOn " ")]
private def wordstsql : List (String × List String) := [
  ("Keyword", "select insert update delete create drop alter truncate from where into values default on index view trigger schema database function procedure user transaction unique primary foreign key references constraint check null true false unknown as is case when then else end distinct group by order asc desc having with recursive limit fetch first last next rows row only over partition range window current join inner outer full cross natural lateral using set collate coalesce nullif if top percent print while break declare begin commit rollback savepoint grant revoke privileges cascade restrict column add integer double precision dec boolean character blob clob interval zone hour minute second array identity current_date current_time trim extract session system public varying localtimestamp without at local national open close for goto returns language sql exception exec execute prepare deallocate read write isolation level temporary use describe authorization escape match deferrable initially deferred immediate go output merge bulk backup restore deny ignore rollup cube sets within filter no action sequence connect start release save load data bit_length char_length character_length mod position overlay translate both leading trailing names deterministic constraints result locator current_schema before after of each whenever domain role unnest object out inout input off value size scope module condition map path class work state get option sqlstate sqlcode statement localtime".splitOn " "),
  ("NameClass", "table int smallint tinyint bigint float real decimal numeric bit char binary varbinary varchar nvarchar nchar text ntext date time datetime datetime2 smalldatetime timestamp xml money smallmoney cursor".splitOn " "),
  ("OperatorWord", "not and or in exists some any all like between union intersect except".splitOn " "),
  ("NameFunction", "left right cast count sum min max avg round replace year month day current_timestamp lower upper concat substring ltrim rtrim abs floor ceiling power sqrt convert format datediff row_number dense_rank rank string_agg getdate isnull datename getutcdate len charindex try_cast grouping count_big session_user current_user system_user schema_name log exp sin cos rand schema_id".splitOn " ")]

private inductive Dialect | ansi | mysql | postgres | plpgsql | tsql deriving BEq
private def sqlTable : Dialect → List (String × List String)
  | .ansi => wordssql | .mysql => wordsmysql | .postgres => wordspostgres
  | .plpgsql => wordsplpgsql | .tsql => wordstsql
private def nestedComment : Chars → Nat → Nat → Nat
  | [], _, n => n
  | '/'::'*'::ts, d, n => nestedComment ts (d+1) (n+2)
  | '*'::'/'::ts, d, n => if d <= 1 then n+2 else nestedComment ts (d-1) (n+2)
  | _::ts, d, n => nestedComment ts d (n+1)

private def sqlStep (dial : Dialect) : Step Unit := fun xs u =>
  let c := head xs
  let ret := one u
  let pg := dial == .postgres || dial == .plpgsql
  let ms := dial == .tsql
  let my := dial == .mysql
  let pgword := fun d => word d || d.toNat >= 128
  if ws c then ret (if dial == .postgres then "Text" else "TextWhitespace") (nWhile ws xs)
  else if sw xs "--" || my && c == '#' then ret "CommentSingle" (nLineNL xs)
  else if sw xs "/*" then ret "CommentMultiline" (nestedComment (xs.drop 2) 1 2)
  else if inS "\"'" c then
    let n := quoted xs false
    ret (if c == '\'' then "LiteralStringSingle" else if pg || ms then "LiteralStringName" else "LiteralStringDouble")
      (if n == 0 then xs.length else n)
  else if ms && (sw xs "0x" || sw xs "0X") && hex (atC xs 2) then
    ret "LiteralNumberHex" (2+nWhile hex (xs.drop 2))
  else if digit c || c == '.' && (pg || ms && digit (atC xs 1)) then
    let j := nWhile digit xs
    let k := if atC xs j == '.' then takeDigits xs (j+1) else j
    let e := expEnd xs k
    if pg || ms && e > j then ret "LiteralNumberFloat" e else ret "LiteralNumberInteger" j
  else if pg && c == '$' && digit (atC xs 1) then ret "NameVariable" (takeDigits xs 1)
  else if dial == .postgres && c == '$' then
    let n := 1+nWhile word xs.tail
    let key := front xs (n+1)
    let k := if atC xs n == '$' then through xs (n+1) key else 0
    if k > 0 then ret "LiteralStringHeredoc" k else ret "Error" 1
  else if pg && c == ':' && (atC xs 1).isAlpha then ret "NameVariable" (1+nWhile pgword xs.tail)
  else if (ms || pg) && sw xs "::" || dial == .plpgsql && sw xs ":=" then ret "Operator" 2
  else if ms && inS "#@" c then
    let j := nWhile (· == c) xs
    let k := nWhile pgword (xs.drop j)
    if k == 0 then ret "Error" 1
    else ret (if c == '#' then "Name" else if j > 1 then "NameBuiltin" else "NameVariable") (j+k)
  else if ms && c == '[' && through xs 1 "]" > 0 then
    let n := through xs 1 "]"
    (u,[("Operator",1),("Name",n-2),("Operator",1)])
  else if c.isAlpha || c == '_' || ms && c.toNat >= 128 then
    let j := nWhile pgword xs
    let w := (front xs j).toLower
    match (sqlTable dial).find? (fun entry => entry.2.contains w) with
    | some (k,_) => ret k j
    | none =>
      if my && head ((xs.drop j).dropWhile ws) == '(' then ret "NameFunction" j
      else ret "Name" (if dial == .ansi then nWhile (fun d => pgword d || d == '$') xs else j)
  else if inS (if ms then ".,();" else if pg then ",;()[]{}:" else ".,;()[]:") c then
    ret "Punctuation" 1
  else if inS (if ms then "+-*/%<>=&|^~" else "+-*/%<>=&|^~!?@#`") c then ret "Operator" 1
  else ret "Error" 1

private def cssprop := "border-bottom-right-radius transition-timing-function animation-iteration-count animation-timing-function border-bottom-left-radius border-top-right-radius border-top-left-radius animation-composition background-attachment background-blend-mode font-feature-settings grid-template-columns text-decoration-color text-decoration-style text-underline-offset animation-play-state box-decoration-break text-decoration-line overflow-clip-margin animation-direction animation-fill-mode backface-visibility background-position border-bottom-color border-bottom-style border-bottom-width border-image-outset border-image-repeat border-image-source font-optical-sizing grid-template-areas list-style-position margin-inline-start transition-duration transition-property alignment-baseline animation-duration border-block-color border-block-start border-image-slice border-image-width border-right-color border-right-style border-right-width grid-template-rows margin-block-start perspective-origin background-origin background-repeat border-left-color border-left-style border-left-width column-rule-color column-rule-style column-rule-width counter-increment font-variant-caps grid-auto-columns grid-column-start margin-inline-end page-break-before page-break-inside dominant-baseline background-color background-image border-block-end border-top-color border-top-style border-top-width font-size-adjust list-style-image margin-block-end page-break-after scroll-snap-type transform-origin transition-delay animation-delay background-clip background-size border-collapse grid-column-end image-rendering justify-content list-style-type object-position scroll-behavior scrollbar-color scrollbar-width text-align-last text-decoration transform-style animation-name baseline-shift border-spacing container-name container-type flex-direction grid-auto-flow grid-auto-rows grid-row-start letter-spacing mix-blend-mode outline-offset padding-bottom padding-inline scroll-padding text-transform vertical-align align-content border-bottom border-radius counter-reset grid-template justify-items margin-bottom margin-inline outline-color outline-style outline-width overflow-wrap padding-block padding-right place-content scroll-margin text-overflow shape-outside border-inline aspect-ratio border-block border-color border-image border-right border-style border-width break-before break-inside caption-side color-scheme column-count column-width font-kerning font-stretch font-variant grid-row-end justify-self margin-block margin-right padding-left table-layout unicode-bidi word-spacing writing-mode fill-opacity align-items border-left break-after caret-color column-fill column-rule column-span empty-cells flex-shrink font-family font-weight grid-column inline-size line-height margin-left padding-top perspective place-items text-indent text-shadow user-select white-space will-change text-anchor align-self appearance background block-size border-top box-shadow box-sizing column-gap flex-basis font-style line-break list-style margin-top mask-image max-height min-height object-fit overflow-x overflow-y place-self text-align transition visibility word-break animation clip-path container direction flex-flow flex-grow flex-wrap font-size grid-area isolation max-width min-width transform translate word-wrap fill-rule grid-row overflow position columns contain content display hyphens opacity orphans outline padding row-gap z-index border bottom cursor filter height margin quotes resize rotate widows clear color float inset order right scale width clip flex font grid left mask fill page all gap top".splitOn " "
private def cssval := "lightgoldenrodyellow mediumspringgreen mediumaquamarine mediumslateblue mediumturquoise mediumvioletred blanchedalmond cornflowerblue darkolivegreen lightslategray lightslategrey lightsteelblue mediumseagreen column-reverse darkgoldenrod darkslateblue darkslategray darkslategrey darkturquoise lavenderblush lightseagreen palegoldenrod paleturquoise palevioletred rebeccapurple space-between antiquewhite darkseagreen lemonchiffon lightskyblue mediumorchid mediumpurple midnightblue currentColor space-around inline-block inline-table line-through wrap-reverse darkmagenta deepskyblue floralwhite forestgreen greenyellow lightsalmon lightyellow navajowhite saddlebrown springgreen yellowgreen transparent inline-flex content-box padding-box lower-alpha upper-alpha not-allowed row-reverse ease-in-out aquamarine blueviolet chartreuse darkorange darkorchid darksalmon darkviolet dodgerblue ghostwhite lightcoral lightgreen mediumblue papayawhip powderblue sandybrown whitesmoke flex-start table-cell border-box sans-serif small-caps capitalize break-word horizontal scale-down container aliceblue burlywood cadetblue chocolate darkgreen darkkhaki firebrick gainsboro goldenrod indianred lawngreen lightblue lightcyan lightgray lightgrey lightpink limegreen mintcream mistyrose olivedrab orangered palegreen peachpuff rosybrown royalblue slateblue slategray slategrey steelblue turquoise list-item table-row no-repeat monospace underline crosshair uppercase lowercase backwards alternate landscape mandatory proximity cornsilk darkblue darkcyan darkgray darkgrey deeppink honeydew lavender moccasin seagreen seashell baseline flex-end absolute relative collapse ellipsis repeat-x repeat-y xx-small xx-large overline pre-line pre-wrap forwards infinite ease-out portrait vertical contain crimson darkred dimgray dimgrey fuchsia hotpink magenta oldlace skyblue thistle inherit initial justify stretch visible outside decimal cursive fantasy smaller x-small x-large lighter oblique pointer default reverse running ease-in bottom column bisque indigo maroon orange orchid purple salmon sienna silver tomato violet yellow normal center middle inline sticky static hidden scroll repeat inside circle square medium larger italic bolder dashed dotted double groove outset nowrap paused linear always screen smooth color inset right azure beige black brown coral green ivory khaki linen olive wheat white unset start block table fixed cover round space serif small large blink solid ridge thick avoid clip flex left fill page aqua blue cyan gold gray grey lime navy peru pink plum snow teal auto none disc bold thin text wait help move wrap both ease all top red tan end row pre ltr rtl to".splitOn " "
private def cssfun := "repeating-linear-gradient repeating-radial-gradient linear-gradient radial-gradient cubic-bezier translate3d perspective drop-shadow translateX translateY translateZ brightness hue-rotate translate grayscale matrix3d rotate3d contrast saturate counter rotateX rotateY rotateZ scale3d opacity ellipse polygon matrix rotate scaleX scaleY scaleZ invert circle scale skewX skewY steps sepia inset rgba hsla attr calc blur rect rgb hsl hwb url".splitOn " "
private def cssunit := "vmin vmax grad turn dpcm dppx rem kHz deg rad dpi px em ch ex vw vh cm mm in pc pt ms Hz q s".splitOn " "
private inductive CMode | sel | atRule | decl | val | fn deriving BEq
private def cssIdent (c : Char) := word c || c == '-' || c.toNat >= 128
private def cssStep : Step (List CMode) := fun xs stack =>
  let c := head xs
  let m := stack.headD .sel
  let ret := one stack
  let sel := m == .sel || m == .atRule
  if ws c then ret "Text" (nWhile ws xs)
  else if sw xs "/*" && through xs 2 "*/" > 0 then ret "Comment" (through xs 2 "*/")
  else if inS "\"'" c && quoted xs true false > 0 then
    ret (if c == '"' then "LiteralStringDouble" else "LiteralStringSingle") (quoted xs)
  else if sel then
    let j := if sw xs "::" then 2 else 1
    let n := nWhile cssIdent (xs.drop j)
    if inS "@.:#" c && n > 0 then
      let k := if c == '@' then "Keyword" else if c == '.' then "NameClass"
        else if c == ':' then "NameDecorator" else "NameNamespace"
      (if c == '@' then .atRule::stack else stack, [("Punctuation",j),(k,n)])
    else if c == '{' then
      one (if m == .atRule then .sel::stack.tail else .decl::stack) "Punctuation" 1
    else if c == '}' && !stack.isEmpty || c == ';' && m == .atRule then
      one stack.tail "Punctuation" 1
    else if cssIdent c then ret "NameTag" (nWhile cssIdent xs)
    else if inS "@!$%^&*()+=:;,.?|/><~[]" c then ret "Operator" 1
    else ret "Error" 1
  else if let some pref := ["-webkit-","-moz-","-ms-","-o-","-khtml-"].find? (sw xs) then
    ret "KeywordPseudo" pref.length
  else if m == .decl then
    let n := nWhile cssIdent xs
    let s := nWhile ws (xs.drop n)
    if c == '}' then one stack.tail "Punctuation" 1
    else if c == ';' then ret "Punctuation" 1
    else if n > 0 && (c != '-' || sw xs "--") && atC xs (n+s) == ':' then
      let k := if sw xs "--" then "NameVariable" else if cssprop.contains (front xs n) then "Keyword" else "Name"
      (.val::stack,[ (k,n),("Text",s),("Punctuation",1)])
    else ret "Error" 1
  else
    let signed := if inS "+-" c then 1 else 0
    let i := takeDigits xs signed
    let j := fracEnd xs i
    if c == ';' then one (if m == .fn then stack.tail.tail else stack.tail) "Punctuation" 1
    else if c == '}' then one stack.tail.tail "Punctuation" 1
    else if c == ')' && m == .fn then one stack.tail "Punctuation" 1
    else if inS "(),[]" c then ret "Punctuation" 1
    else if sw xs "!important" then ret "CommentPreproc" 10
    else if c == '#' && (atC xs 1).isAlphanum then
      ret "LiteralNumberHex" (1 + nWhile Char.isAlphanum (xs.tail.take 6))
    else if j > signed then
      let endN := if atC xs j == '%' then 1 else constLen (xs.drop j) cssunit
      (stack, [(if j > i then "LiteralNumberFloat" else "LiteralNumberInteger",j),("KeywordType",endN)])
    else if (word c || c.toNat >= 128) then
      let n := nWhile cssIdent xs
      let w := front xs n
      if atC xs n == '(' then
        let k := if cssfun.contains w then "NameBuiltin" else "NameFunction"
        let e := if w == "url" then through xs (n+1) ")" else 0
        if e > 0 then
          let v := atC xs (n+1)
          let vk := if v == '"' then "LiteralStringDouble" else if v == '\'' then "LiteralStringSingle" else "LiteralStringOther"
          (stack,[(k,n),("Punctuation",1),(vk,e-n-2),("Punctuation",1)])
        else (.fn::stack,[(k,n),("Punctuation",1)])
      else
        let v := constLen xs cssval
        if v > 0 then ret "KeywordConstant" v
        else ret "Name" (if m == .fn then nWhile (fun d => word d || d.toNat >= 128) xs else n)
    else if inS "@!%^&*+=:.?|/><~-" c then ret "Operator" 1
    else ret "Error" 1

private def cssLex := scan cssStep []


-- Embedded lexers describe adjacent spans of the original payload, so even an
-- embedded lexer which adds a synthetic final newline cannot eat the end tag.
private abbrev Embed := String → Chars → Pieces
private def boundedPieces : List Tok → Nat → Pieces
  | [], n => if n == 0 then [] else [("Text",n)]
  | _::_, 0 => []
  | t::ts, n+1 =>
    let k := min (n+1) t.val.length
    (t.kind,k)::boundedPieces ts (n+1-k)

private def tagChar (c : Char) := unicodeWord c || inS "-:." c
private inductive HMode | root | attrs (raw : String) | aval (raw : String)
private def closeInfo (xs : Chars) : Option (String × Nat × Pieces) := Id.run do
  if head xs != '<' then return none
  let a := nWhile ws xs.tail
  if atC xs (1+a) != '/' then return none
  let b := nWhile ws (xs.drop (2+a))
  let name := (xs.drop (2+a+b)).takeWhile tagChar
  if name.isEmpty then return none
  let i := 2+a+b+name.length
  let d := nWhile ws (xs.drop i)
  if atC xs (i+d) != '>' then return none
  return some ((String.ofList name).toLower,i+d+1,[("Punctuation",1),("Text",a),("Punctuation",1),
    ("Text",b),("NameTag",name.length),("Text",d),("Punctuation",1)])

private def rawEnd (name : String) : Chars → Nat → Option (Nat × Pieces)
  | [], _ => none
  | c::cs, i =>
    if c == '<' then
      match closeInfo (c::cs) with
      | some (s,_,p) => if s == name then some (i,p) else rawEnd name cs (i+1)
      | none => rawEnd name cs (i+1)
    else rawEnd name cs (i+1)
private def htmlStep (xml : Bool) (embed : Embed) : Step HMode := fun xs state =>
  let c := head xs
  let ret := one state
  match state with
  | .root =>
    if c == '&' then
      let n := 1 + nWhile (fun d => !ws d && d != ';') xs.tail
      if atC xs n == ';' then ret "NameEntity" (n+1) else ret "Error" 1
    else if c != '<' then ret "Text" (nWhile (fun d => !inS "<&" d) xs)
    else if sw xs "<!--" then
      let n := through xs 4 "-->"
      ret "Comment" (if n == 0 then xs.length else n)
    else if (if xml then front xs 9 == "<![CDATA[" else (front xs 9).toLower == "<![cdata[") &&
        through xs 9 "]]>" > 0 then ret "CommentPreproc" (through xs 9 "]]>")
    else if sw xs "<!" && through xs 2 ">" > 0 then ret "CommentPreproc" (through xs 2 ">")
    else if sw xs "<?" && through xs 2 "?>" > 0 then ret "CommentPreproc" (through xs 2 "?>")
    else if let some (_,n,p) := closeInfo xs then
      if xml then ret "NameTag" n else (state,p)
    else
      let s := nWhile ws xs.tail
      let ns := xs.drop (1+s)
      let raw := if !xml && (front ns 6).toLower == "script" then "script"
        else if !xml && (front ns 5).toLower == "style" then "style" else ""
      let n := if raw.isEmpty then nWhile tagChar ns else raw.length
      if n == 0 then ret "Error" 1
      else if xml then one (.attrs raw) "NameTag" (1+s+n)
      else (.attrs raw,[("Punctuation",1),("Text",s),("NameTag",n)])
  | .attrs raw =>
    let slash := if c == '/' then 1 else 0
    let space := if slash > 0 then nWhile ws xs.tail else 0
    let n := slash+space+1
    if ws c then ret "Text" (nWhile ws xs)
    else if atC xs (n-1) == '>' then
      let ps : Pieces := if xml then [("NameTag",n)] else [("Punctuation",slash),("Text",space),("Punctuation",1)]
      if raw.isEmpty then (.root,ps)
      else
        let body := xs.drop n
        match rawEnd raw body 0 with
        | none => (.root,ps ++ [("Error",nLine body)])
        | some (len,cl) =>
          (.root, ps ++ embed (if raw == "script" then "JavaScript" else "CSS") (body.take len) ++ cl)
    else
      let j := nWhile (if xml then tagChar else fun d => unicodeWord d || inS "-:" d) xs
      let b := nWhile ws (xs.drop j)
      if j > 0 && atC xs (j+b) == '=' then
        let w := nWhile ws (xs.drop (j+b+1))
        let ps := if xml then [("NameAttribute",j+b+1),("Text",w)]
          else [("NameAttribute",j+b),("Operator",1),("Text",w)]
        (.aval raw, ps)
      else if j > 0 then ret (if xml then "Error" else "NameAttribute") j
      else ret "Error" 1
  | .aval raw =>
    let q := if inS "\"'" c then quoted xs false else 0
    let n := if q > 0 then q else nWhile (fun d => !ws d && d != '>') xs
    if n > 0 then one (.attrs raw) "LiteralString" n
    else if xml && ws c then ret "Text" (nWhile ws xs)
    else if c == '\n' then one .root "Text" 1 else ret "Error" 1


private def fenceEnd : Chars → Bool → Nat → Option Nat
  | [], _, _ => none
  | c::cs, bol, n =>
    if bol && sw (c::cs) "```" && ((cs.drop 2).isEmpty || atC cs 2 == '\n') then some n
    else fenceEnd cs (c == '\n') (n+1)

private def mdFence (xs : Chars) (embed : Embed) : Option Pieces := do
  let lang := (xs.drop 3).takeWhile unicodeWord
  let n := 3 + lang.length
  if atC xs n != '\n' then none else
    let body := xs.drop (n+1)
    let len ← fenceEnd body true 0
    return [("LiteralString",n+1)] ++ embed (String.ofList lang) (body.take len) ++ [("LiteralString",3)]
private def mdEndOK (xs : Chars) := !xs.isEmpty && !unicodeWord (head xs)
private def mdStrong (a : Char) : Chars → Nat → Nat
  | [], _ => 0
  | c::cs, n =>
    if c == '\n' then 0
    else if c == a && head cs == a && mdEndOK cs.tail then n+2
    else mdStrong a cs (n+1)
private def mdEmph (xs : Chars) :=
  let c := head xs
  let n := 1 + nWhile (fun d => d != c && d != '\n') xs.tail
  if atC xs n == c && mdEndOK (xs.drop (n+1)) then ("GenericEmph",n+1)
  else if atC xs 1 == c then ("GenericStrong",mdStrong c (xs.drop 2) 2) else ("",0)
private def mdEntity (xs : Chars) : Nat := Id.run do
  let ok := fun d => unicodeWord d || inS ":/" d
  if !ok (atC xs 1) then return 0
  let rec go : Chars → Nat → Nat
    | [], n => n
    | c::cs, n =>
      if ok c || (inS "#@" c && ok (head cs)) then go cs (n+1) else n
  return go xs.tail 1

private def mdBlock (xs : Chars) : Option (Bool × Pieces) := Id.run do
  let pad := nWhile ws xs
  let ys := xs.drop pad
  let c := head ys
  if c == '>' && ws (atC ys 1) then
    let body := ys.drop 2
    let n := nLine body
    if n > 0 && atC body n == '\n' then
      return some (true,[("Keyword",pad+2),("GenericEmph",n+1)])
  let num := nWhile digit ys
  let basic := if num > 0 && sw (ys.drop num) ". " then num+1
    else if inS "*-" c && ws (atC ys 1) then 1 else 0
  if basic > 0 then
    let check := inS "*-" c && (sw ys.tail " [ ] " || sw ys.tail " [x] " || sw ys.tail " [X] ") &&
      nLine (ys.drop 6) > 0
    let n := if check then 5 else basic
    let body := ys.drop (n+1)
    let len := nLine body
    if len > 0 && atC body len == '\n' then
      return some (atC ys n == '\n',[("Text",pad),("Keyword",n),("Text",1)])
  return none

private def mdStep (embed : Embed) : Step (Bool × Bool × Bool) := fun xs (bol,gap,listLine) =>
  let c := head xs
  let ret := fun k n => let b := atC xs (n-1) == '\n'; one (b,false,listLine && !b) k n
  let fence := if bol && sw xs "```" then mdFence xs embed else none
  if let some ps := fence then ((false,false,false),ps)
  else if bol && c == '#' && atC xs 1 != '#' && nLine (xs.drop 2) > 0 &&
      atC xs (2+nLine (xs.drop 2)) == '\n' then ret "GenericHeading" (3+nLine (xs.drop 2))
  else if bol && sw xs "##" && nLine xs > 2 && atC xs (nLine xs) == '\n' then
    ret "GenericSubheading" (nLineNL xs)
  else if let some (b,p) := (if bol then mdBlock xs else none) then ((b,false,p.getLast? == some ("Text",1)),p)
  else if c == '\\' && !xs.tail.isEmpty then ret "Text" 2
  else if inS "#@" c && mdEntity xs > 0 then ret "NameEntity" (mdEntity xs)
  else if c == '[' then
    let j := 1+nWhile (· != ']') xs.tail
    let k := if j > 1 && sw (xs.drop j) "](" then through xs (j+2) ")" else 0
    if k > j+3 then ((false,false,listLine),[("Text",1),("NameTag",j-1),("Text",2),("NameAttribute",k-j-3),("Text",1)])
    else ret "Text" 1
  else if c == '`' then
    let n := through xs 1 "`"
    if n > 2 then ret "LiteralStringBacktick" n else ret "Text" 1
  else if gap && inS "_*" c then
    let (k,n) := mdEmph xs
    if n > 0 then ret k n else ret "Text" 1
  else if gap && sw xs "~~" then
    let n := 2+nWhile (· != '~') (xs.drop 2)
    if n > 2 && sw (xs.drop n) "~~" && mdEndOK (xs.drop (n+2)) then ret "GenericDeleted" (n+2)
    else ret "Text" 1
  else if ws c then
    let n := if c == '\n' then 1 else nWhile (fun d => ws d && d != '\n') xs
    one (c == '\n', c != '\n' || !listLine, listLine && c != '\n') "Text" n
  else
    let n := nWhile (fun d => !ws d && !inS "\\#@[$`_*~" d) xs
    ret "Text" (max 1 n)


-- Built-in handlers for common embedded code. A caller can substitute its
-- full language implementation with lexWith, without an import cycle.
private def among (w words : String) := (words.splitOn " ").contains w
private def codeNum (xs : Chars) (under plainDot : Bool) : String × Nat :=
  let digs := fun c => digit c || under && c == '_'
  if (sw xs "0x" || sw xs "0X") && hex (atC xs 2) then
    ("LiteralNumberHex",2+nWhile (fun d => hex d || under && d == '_') (xs.drop 2))
  else if sw xs "0b" || sw xs "0B" then ("LiteralNumberBin",2+nWhile (inS "01_") (xs.drop 2))
  else if sw xs "0o" || sw xs "0O" then ("LiteralNumberOct",2+nWhile (inS "01234567_") (xs.drop 2))
  else
    let i := nWhile digs xs
    let j := if atC xs i == '.' && (plainDot || digit (atC xs (i+1))) then
      i+1+nWhile digs (xs.drop (i+1)) else i
    let k := expEnd xs j
    (if k > i then "LiteralNumberFloat" else "LiteralNumberInteger",k)

private def jsWord (w : String) :=
  if among w "function var let" then "KeywordDeclaration"
  else if among w "const export class extends enum super async await import static implements interface package private protected public abstract boolean byte char double final float goto int long native short synchronized throws transient volatile" then "KeywordReserved"
  else if among w "true false null undefined NaN Infinity" then "KeywordConstant"
  else if among w "break case catch continue debugger default delete do else finally for if in instanceof new of return switch this throw try typeof void while with yield" then "Keyword"
  else if among w "Array Boolean Date Error EvalError Function Math Number Object RangeError ReferenceError RegExp String SyntaxError TypeError URIError Promise Map Set WeakMap WeakSet Proxy Symbol ArrayBuffer Uint8Array Int8Array Int16Array Uint16Array Int32Array Uint32Array Float32Array Float64Array DataView decodeURI decodeURIComponent encodeURI encodeURIComponent eval escape isFinite isNaN parseFloat parseInt unescape document window location navigator" then "NameBuiltin"
  else "NameOther"

private inductive JZone | template | expr (depth : Nat)
private def jsStep : Step (List JZone × Bool) := fun xs (stack,regexp) =>
  let c := head xs
  let ret := fun r => one (stack,r)
  let templ := match stack with | .template::_ => true | _ => false
  let level := match stack with | .expr n::_ => some n | _ => none
  if templ then
    if sw xs "${" then one (.expr 0::stack,true) "LiteralStringInterpol" 2
    else if c == '`' then one (stack.tail,false) "LiteralStringBacktick" 1
    else if c == '\\' && !xs.tail.isEmpty then ret false "LiteralStringBacktick" 2
    else ret false "LiteralStringBacktick" (max 1 (nWhile (fun d => !inS "`\\$" d) xs))
  else if ws c then ret regexp "Text" (nWhile ws xs)
  else if sw xs "//" && atC xs (nLine xs) == '\n' then ret true "CommentSingle" (nLineNL xs)
  else if sw xs "/*" && through xs 2 "*/" > 0 then ret regexp "CommentMultiline" (through xs 2 "*/")
  else if c == '/' && regexp then
    let n := through xs 1 "/" true true
    if n > 2 then ret false "LiteralStringRegex" (n+nWhile (inS "gimsyud") (xs.drop n))
    else ret true "Error" (max 1 (nLine xs))
  else if c == '`' then one (.template::stack,false) "LiteralStringBacktick" 1
  else if inS "\"'" c && quoted xs > 0 then ret false (if c == '"' then "LiteralStringDouble" else "LiteralStringSingle") (quoted xs)
  else if digit c then let (k,n) := codeNum xs true true; ret false k n
  else if unicodeWord c || c == '$' then
    let n := nWhile (fun d => unicodeWord d || d == '$') xs
    let k := jsWord (front xs n)
    ret (k == "Keyword" || k == "KeywordDeclaration" || k == "KeywordReserved") k n
  else if c == '}' && level.isSome then
    let d := level.getD 0
    if d == 0 then one (stack.tail,false) "LiteralStringInterpol" 1
    else one (.expr (d-1)::stack.tail,false) "Punctuation" 1
  else if c == '{' && level.isSome then one (.expr (level.getD 0 + 1)::stack.tail,true) "Punctuation" 1
  else if sw xs "=>" then ret true "Punctuation" 2
  else if inS "[]{}(),.;" c then ret (!inS "])}." c) "Punctuation" 1
  else if inS "+-*/%!=?:~^&|<>" c then ret true "Operator" 1
  else ret false "Error" 1

private def pyWord (w : String) :=
  if among w "False None True" then "KeywordConstant"
  else if among w "and in is not or" then "OperatorWord"
  else if among w "from import" then "KeywordNamespace"
  else if among w "as assert async await break class continue def del elif else except finally for global if lambda nonlocal pass raise return try while with yield" then "Keyword"
  else if among w "self cls Ellipsis NotImplemented" then "NameBuiltinPseudo"
  else if among w "__name__ __file__ __all__ __doc__ __package__ __dict__" then "NameVariableMagic"
  else if among w "abs all any ascii bin bool breakpoint bytearray bytes callable chr classmethod compile complex delattr dict dir divmod enumerate eval exec filter float format frozenset getattr globals hasattr hash help hex id input int isinstance issubclass iter len list locals map max memoryview min next object oct open ord pow print property range repr reversed round set setattr slice sorted staticmethod str sum super tuple type vars zip __import__" then "NameBuiltin"
  else if among w "Exception ValueError TypeError RuntimeError KeyError IndexError OSError ImportError AssertionError BaseException StopIteration AttributeError" then "NameException"
  else "Name"
private inductive PZone | quoted (q : String) (f raw : Bool) | expr | formatPart (q : String) | pending (kind : String)
private def escSize (xs : Chars) :=
  let d := atC xs 1
  let k := if d == 'x' then 2 else if d == 'u' then 4 else if d == 'U' then 8 else 0
  if k > 0 && ((xs.drop 2).take k).length == k && ((xs.drop 2).take k).all hex then k+2
  else if inS "01234567" d then 1+nWhile (inS "01234567") (xs.tail.take 3)
  else if inS "\\\"'abfnrtv\n" d then 2 else 0
private def pyStep : Step (List PZone) := fun xs stack =>
  let c := head xs
  let ret := one stack
  let strInfo := match stack with | (.quoted q f raw)::_ => some (q,f,raw) | _ => none
  let inExpr := match stack with | .expr::_ => true | _ => false
  let fmt := match stack with | .formatPart _::_ => true | _ => false
  let pend := match stack with | .pending k::_ => k | _ => ""
  let outer := if pend.isEmpty then stack else stack.tail
  if let some (q,f,raw) := strInfo then
    let k := if q.startsWith "\"" then "LiteralStringDouble" else "LiteralStringSingle"
    if sw xs q then one stack.tail k q.length
    else if f && (sw xs "{{" || sw xs "}}") then ret "LiteralStringEscape" 2
    else if f && c == '{' then one (.expr::stack) "LiteralStringInterpol" 1
    else if c == '\\' && !raw && escSize xs > 0 then ret "LiteralStringEscape" (escSize xs)
    else if c == '\\' && !xs.tail.isEmpty then ret k 2
    else if c == '\n' && q.length == 1 then one stack.tail "Text" 1
    else ret k (max 1 (nWhile (fun d => d != head q.toList && d != '\\' && d != '\n' && !(f && inS "{}" d)) xs))
  else if fmt then
    match stack with
    | .formatPart q::ps =>
      if c == '}' then one ps "LiteralStringInterpol" 1
      else ret (if q.startsWith "\"" then "LiteralStringDouble" else "LiteralStringSingle") (nWhile (· != '}') xs)
    | _ => ret "Text" 1
  else if inExpr && c == '}' then one stack.tail "LiteralStringInterpol" 1
  else if inExpr && c == '!' && inS "rsa" (atC xs 1) then ret "LiteralStringInterpol" 2
  else if inExpr && c == ':' then
    let q := match stack.tail with | .quoted q _ _::_ => q | _ => "'"
    one (.formatPart q::stack.tail) "LiteralStringInterpol" 1
  else if ws c then one (if c == '\n' || (xs.takeWhile ws).contains '\n' then outer else stack) "Text" (nWhile ws xs)
  else if c == '#' then one outer "CommentSingle" (nLine xs)
  else if inS "\"'" c then
    let mark := String.singleton c
    let tri := mark ++ mark ++ mark
    let q := if sw xs tri then tri else mark
    let f := pend == "f" || pend == "fr" || pend == "rf"
    let raw := pend == "r" || pend == "fr" || pend == "rf" || pend == "br" || pend == "rb"
    one (.quoted q f raw::outer) (if c == '"' then "LiteralStringDouble" else "LiteralStringSingle") q.length
  else if digit c || c == '.' && digit (atC xs 1) then
    let (k,n) := codeNum xs true true; one outer k n
  else if c == '@' && unicodeWord (atC xs 1) then one outer "NameDecorator" (1+nWhile (fun d => unicodeWord d || d == '.') xs.tail)
  else if unicodeWord c then
    let n := nWhile unicodeWord xs
    let w := front xs n
    let lo := w.toLower
    if pend == "fun" then one outer (if w.startsWith "__" && w.endsWith "__" then "NameFunctionMagic" else "NameFunction") n
    else if pend == "class" then one outer "NameClass" n
    else if pend == "module" || pend == "from" then
      let j := nWhile (fun d => unicodeWord d || d == '.') xs
      one (if pend == "from" then .pending "afterFrom"::outer else outer) "NameNamespace" j
    else if w == "import" then one (if pend == "afterFrom" then outer else .pending "module"::outer) "KeywordNamespace" n
    else if w == "from" then one (.pending "from"::outer) "KeywordNamespace" n
    else if w == "def" then one (.pending "fun"::outer) "Keyword" n
    else if w == "class" then one (.pending "class"::outer) "Keyword" n
    else if among lo "f u r b fr rf br rb" && inS "'\"" (atC xs n) then
      one (.pending lo::outer) "LiteralStringAffix" n
    else one outer (pyWord w) n
  else if inS ":,;(){}[]" c then one outer "Punctuation" 1
  else one outer (if inS "-+*/.=@~<>!|^&%" c then "Operator" else "Error") 1

private def goStep : Step Unit := fun xs u =>
  let c := head xs
  let ret := one u
  if ws c then ret "TextWhitespace" (nWhile ws xs)
  else if sw xs "//" then ret (if ws (atC xs 2) then "CommentSingle" else "CommentPreproc") (nLine xs)
  else if sw xs "/*" then let n := through xs 2 "*/"; ret "CommentMultiline" (if n == 0 then xs.length else n)
  else if inS "'\"`" c && quoted xs (c != '`') > 0 then
    ret (if c == '\'' then "LiteralStringChar" else "LiteralString") (quoted xs (c != '`'))
  else if digit c || c == '.' && digit (atC xs 1) then let (k,n) := codeNum xs true true; ret k n
  else if unicodeWord c then
    let j := nWhile unicodeWord xs
    let w := front xs j
    let k := if among w "package import" then "KeywordNamespace"
      else if among w "var const type struct func interface chan map" then "KeywordDeclaration"
      else if among w "break case continue default defer else fallthrough for go goto if range return select switch" then "Keyword"
      else if among w "true false iota nil" then "KeywordConstant"
      else if among w "any bool byte complex64 complex128 error float32 float64 int int8 int16 int32 int64 rune string uint uint8 uint16 uint32 uint64 uintptr" then "KeywordType"
      else if among w "append cap clear close complex copy delete imag len make max min new panic print println real recover" then "NameBuiltin"
      else if atC xs j == '(' then "NameFunction" else "NameOther"
    ret k j
  else if sw xs ":=" || sw xs "==" then ret "Operator" 2
  else ret (if inS ".,:;(){}[]=" c then "Punctuation" else "Operator") 1

private def shStep : Step Bool := fun xs inside =>
  let c := head xs
  let ret := one inside
  if c == '$' && unicodeWord (atC xs 1) then ret "NameVariable" (1+nWhile unicodeWord xs.tail)
  else if c == '"' then one (!inside) "LiteralStringDouble" 1
  else if inside then ret "LiteralStringDouble" (max 1 (nWhile (fun d => !inS "\"$" d) xs))
  else if c == '\'' && quoted xs false > 0 then ret "LiteralStringSingle" (quoted xs false)
  else if sw xs "#!" then ret "CommentPreproc" (nLineNL xs)
  else if c == '#' then ret "CommentSingle" (nLine xs)
  else if ws c then ret "Text" (nWhile ws xs)
  else if sw xs "&&" || sw xs "||" then ret "Operator" 2
  else if inS ";&|" c then ret "Punctuation" 1
  else if inS "[]=<>" c then ret "Operator" 1
  else if unicodeWord c then
    let n := nWhile unicodeWord xs
    let w := front xs n
    let k := if atC xs n == '=' then "NameVariable"
      else if among w "if fi else then while do done until for in esac case function elif" then "Keyword"
      else if among w "echo eval export exit cd alias printf break builtin caller command continue declare enable exec false getopts hash help history jobs kill let local mapfile popd pushd pwd read readonly return set shift source test times trap true type typeset ulimit umask unalias unset wait" then "NameBuiltin"
      else "Text"
    ret k n
  else ret "Text" 1


private def propValLen : Chars → Nat → Nat
  | [], n => n
  | '\\'::'\n'::cs, n => propValLen cs (n+2)
  | '\n'::_, n => n
  | _::cs, n => propValLen cs (n+1)
private def propsStep : Step Unit := fun xs u =>
  let c := head xs
  let ret := one u
  if ws c then ret "Text" (nWhile ws xs)
  else if inS "#!" c then ret "CommentSingle" (nLine xs)
  else
    let a := nWhile (fun d => !ws d && !inS ":=" d) xs
    let k := if a == 0 then nWhile (fun d => !ws d) xs else a
    let p := nWhile horiz (xs.drop k)
    let eq := if inS ":=" (atC xs (k+p)) then 1 else 0
    let v := nWhile horiz (xs.drop (k+p+eq))
    if p+eq == 0 then
      ret (if (xs.take k).all (fun d => !inS ":=\\" d) then "NameAttribute" else "Error") k
    else
      (u,[("NameAttribute",k),("Text",p),("Operator",eq),("Text",v),
        ("LiteralString",propValLen (xs.drop (k+p+eq+v)) 0)])

private def systemVal (xs : Chars) : Bool × Pieces :=
  let n := nLine xs
  if atC xs n == '\n' && n > 0 && atC xs (n-1) == '\\' then
    (true,[("LiteralString",n-1),("Text",2)])
  else (false,[("LiteralString",n),("Text",if atC xs n == '\n' then 1 else 0)])
private def systemStep : Step Bool := fun xs cont =>
  let c := head xs
  let ret := one false
  if cont then systemVal xs
  else if ws c then ret "Text" (nWhile ws xs)
  else if inS ";#" c then ret "Comment" (nLine xs)
  else
    let line := xs.takeWhile (· != '\n')
    let k := nWhile (· != '=') line
    if c == '[' && line.getLast? == some ']' then ret "Keyword" line.length
    else if k < line.length then
      let (b,ps) := systemVal (xs.drop (k+1))
      (b,[("NameAttribute",k),("Operator",1)] ++ ps)
    else ret "Error" 1

private def desktopStep : Step Unit := fun xs u =>
  let c := head xs
  let n := nLine xs
  let e := if atC xs n == '\n' then 1 else 0
  if c == '#' then (u,[("CommentSingle",n),("TextWhitespace",e)])
  else if c == '[' && atC xs (n-1) == ']' then (u,[("Keyword",n),("TextWhitespace",e)])
  else
    let a := nWhile (fun d => d.isAlphanum || d == '-') xs
    let sub := if atC xs a == '[' then through (xs.drop a) 1 "]" false true else 0
    let p := nWhile horiz (xs.drop (a+sub))
    let k := a+sub+p
    let v := nWhile horiz (xs.drop (k+1))
    if a > 0 && atC xs k == '=' then
      (u,[("NameAttribute",a),("NameNamespace",sub),("TextWhitespace",p),("Operator",1),
        ("TextWhitespace",v),("LiteralString",n-k-v-1),("TextWhitespace",e)])
    else if n == 0 then one u "TextWhitespace" 1
    else one u "Error" 1

private def graphqlDecls := "subscription implements interface fragment mutation query scalar union enum type input".splitOn " "
private def graphqlLoose := "directive schema extend repeatable on ...".splitOn " "
private def graphqlConst := "ARGUMENT_DEFINITION ENUM ENUM_VALUE FIELD FIELD_DEFINITION FRAGMENT_DEFINITION FRAGMENT_SPREAD INLINE_FRAGMENT INPUT_FIELD_DEFINITION INPUT_OBJECT INTERFACE MUTATION OBJECT QUERY SCALAR SCHEMA SUBSCRIPTION UNION VARIABLE_DEFINITION".splitOn " "
private def graphStep : Step Bool := fun xs ty =>
  let c := head xs
  let ret := one ty
  if ws c then ret "TextWhitespace" (nWhile ws xs)
  else if c == '#' then ret "Comment" (nLine xs)
  else if c == '"' then
    let n := if sw xs "\"\"\"" && through xs 3 "\"\"\"" > 0 then through xs 3 "\"\"\"" else quoted xs
    ret (if n == 3 then "LiteralStringChar" else "LiteralString") (if n == 0 then xs.length else n)
  else if inS "$@" c && word (atC xs 1) then ret (if c == '$' then "NameVariable" else "NameDecorator") (1+nWhile unicodeWord xs.tail)
  else if inS "[](){}" c then one false "Punctuation" 1
  else if c == ':' then one true "Punctuation" 1
  else if inS ",|!=" c then ret "Punctuation" 1
  else if ty && unicodeWord c then one false "NameClass" (nWhile unicodeWord xs)
  else if let some kw := graphqlDecls.find? (sw xs) then one true "KeywordDeclaration" kw.length
  else if let some kw := graphqlLoose.find? (sw xs) then one false "KeywordDeclaration" kw.length
  else if unicodeWord c then
    let w := xs.takeWhile unicodeWord
    ret (if graphqlConst.contains (String.ofList w) then "KeywordConstant" else "NameProperty") w.length
  else if c == '.' && digit (atC xs 1) then ret "LiteralNumberFloat" (expEnd xs (takeDigits xs 1))
  else ret "Error" 1

private def texCmd (xs : Chars) :=
  let n := 1+nWhile (fun d => d.isAlpha || d == '*') xs.tail
  if n == 1 && !xs.tail.isEmpty then 2 else n
private def texStep : Step (String × Bool) := fun xs (mode,opt) =>
  let c := head xs
  let math := !mode.isEmpty
  let ret := one (mode,false)
  if c == '%' then
    let n := nLine xs
    if atC xs n == '\n' then ret "Comment" (n+1) else ret "Error" 1
  else if math && sw xs mode then one ("",false) "LiteralString" mode.length
  else if !math && (sw xs "$$" || sw xs "\\[") then
    one (if c == '$' then "$$" else "\\]",false) "LiteralStringBacktick" 2
  else if !math && (sw xs "\\(" || c == '$') then
    one (if c == '$' then "$" else "\\)",false) "LiteralString" (if c == '$' then 1 else 2)
  else if c == '\\' then one (mode,!math) (if math then "NameVariable" else "Keyword") (texCmd xs)
  else if opt && c == '[' && through xs 1 "]" false true > 0 then
    one (mode,true) "NameAttribute" (through xs 1 "]" false true)
  else if !math then
    if inS "{}^_&" c then ret "NameBuiltin" 1
    else ret "Text" (max 1 (nWhile (fun d => !inS "\\$%{}^_&" d) xs))
  else if digit c then ret "LiteralNumber" (nWhile digit xs)
  else if inS "()+*/-=![]" c then ret "Operator" 1
  else ret "NameBuiltin" (max 1 (nWhile (fun d => !inS "$%\\()+*/-=![]" d && !digit d) xs))


private inductive HttpMode | start | headers (media : String) | body (media : String)
private def protoLen (xs : Chars) := Id.run do
  if !sw xs "HTTP/" then return 0
  let v := (xs.drop 5).takeWhile (fun d => digit d || d == '.')
  return if ["0.9","1.0","1.1","2","2.0","3","3.0"].contains (String.ofList v) then v.length else 0
private def httpStep (embed : Embed) : Step HttpMode := fun xs m =>
  let n := nLine xs
  let nl := if atC xs n == '\n' then 1 else 0
  let c := head xs
  match m with
  | .start =>
    let p := nWhile (fun d => !ws d) xs
    let a := nWhile horiz (xs.drop p)
    let j := p+a
    let v := protoLen xs
    if v > 0 && a > 0 && digit (atC xs j) then
      let b := nWhile digit (xs.drop j)
      let s := nWhile horiz (xs.drop (j+b))
      (.headers "",[("KeywordReserved",4),("Operator",1),("LiteralNumber",v),("Text",a),
        ("LiteralNumber",b),("Text",s),("NameException",n-j-b-s),("Text",nl)])
    else
      let b := nWhile (fun d => !ws d) (xs.drop j)
      let s := nWhile horiz (xs.drop (j+b))
      let i := j+b+s
      let ver := protoLen (xs.drop i)
      if ["GET","POST","PUT","PATCH","DELETE","HEAD","OPTIONS","CONNECT","TRACE"].contains (front xs p)
          && a > 0 && s > 0 && b > 0 && ver > 0 && i+5+ver == n then
        (.headers "",[("NameFunction",p),("Text",a),("NameNamespace",b),("Text",s),
          ("KeywordReserved",4),("Operator",1),("LiteralNumber",ver),("Text",nl)])
      else one .start "Error" (n+nl)
  | .headers med =>
    if c == '\n' then one (.body med) "Text" 1
    else if horiz c && nWhile horiz xs < n then
      let a := nWhile horiz xs
      (m,[("Text",a),("Literal",n-a),("Text",nl)])
    else
      let a := nWhile (fun d => d != ':' && !ws d) xs
      let p := nWhile horiz (xs.drop a)
      let j := a+p+1
      if a > 0 && atC xs (a+p) == ':' && j < n then
        let s := min (n-j-1) (nWhile horiz (xs.drop j))
        let name := (front xs a).toLower
        let v := (front (xs.drop (j+s)) (n-j-s)).toLower
        let mime := (v.splitOn ";").headD ""
        (.headers (if name == "content-type" then mime.trimAscii.toString else med),
          [("Name",a),("Text",p),("Operator",1),("Text",s),("Literal",n-j-s),("Text",nl)])
      else (.body med,[("Error",n),("Text",nl)])
  | .body med =>
    if med.isEmpty then one m "Generic" xs.length
    else if med == "text/plain" then
      let w := ws c
      one m (if w then "TextWhitespace" else "Text") (nWhile (fun d => ws d == w) xs)
    else
      let l := if med.endsWith "/json" || med.endsWith "+json" then "JSON"
        else if med.endsWith "/xml" || med.endsWith "+xml" then "XML"
        else if med == "text/html" then "HTML"
        else if med.endsWith "/javascript" then "JavaScript"
        else if med == "text/css" then "CSS"
        else if med.endsWith "yaml" then "YAML" else "plaintext"
      (m, embed l xs)


/-- Reconstruct source characters in token order, before or after coalescing. -/
def spelling (ts : List Tok) : List Char := ts.flatMap (fun t => t.val.toList)

/-- The diff lexer supplies a missing line terminator to its last nonempty
input line. Other lexers operate on the input characters without padding. -/
def lexInput (lang src : String) : List Char :=
  if lang.toLower == "diff" then withNL src.toList else src.toList

private theorem emit_conserves (ps : Pieces) (xs : Chars) (acc : List Tok) :
    spelling (emitParts ps xs acc).2.reverse ++ (emitParts ps xs acc).1 =
    spelling acc.reverse ++ xs := by
  induction ps generalizing xs acc with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k,n⟩
    cases n with
    | zero => exact ih xs acc
    | succ n =>
      change spelling (emitParts ps (xs.drop (n+1)) (⟨k, String.ofList (xs.take (n+1))⟩::acc)).2.reverse ++
        (emitParts ps (xs.drop (n+1)) (⟨k, String.ofList (xs.take (n+1))⟩::acc)).1 = _
      rw [ih]
      simp [spelling, List.append_assoc]

private theorem run_conserves (f : Step σ) (fuel : Nat) (xs : Chars) (s : σ) (acc : List Tok) :
    spelling (runAux f fuel xs s acc) = spelling acc.reverse ++ xs := by
  induction fuel generalizing xs s acc with
  | zero => cases xs <;> simp [runAux, spelling]
  | succ i ih =>
    cases xs with
    | nil => simp [runAux]
    | cons c cs =>
      cases hstep : f (c::cs) s with
      | mk s' ps =>
        simp only [runAux, hstep]
        rw [ih]
        exact emit_conserves ps (c::cs) acc

private theorem scan_conserves (f : Step σ) (init : σ) (xs : Chars) :
    spelling (scan f init xs) = xs :=
  run_conserves f xs.length xs init []

private inductive CoreKind | json | csv | ini | toml | diff | yaml | sql (d : Dialect)
  | css | props | sysd | desk | graph | tex | xml | plain

private def coreKind (lang : String) : Option CoreKind :=
  match lang.toLower with
  | "json" => some .json
  | "csv" => some .csv
  | "ini" | "cfg" | "dosini" => some .ini
  | "toml" => some .toml
  | "diff" => some .diff
  | "yaml" => some .yaml
  | "sql" => some (.sql .ansi)
  | "mysql" | "mariadb" => some (.sql .mysql)
  | "postgresql sql dialect" | "postgres" | "postgresql" => some (.sql .postgres)
  | "pl/pgsql" | "plpgsql" => some (.sql .plpgsql)
  | "transact-sql" | "tsql" => some (.sql .tsql)
  | "css" => some .css
  | "properties" | "java-properties" => some .props
  | "systemd" => some .sysd
  | "desktop file" | "desktop" | "desktop_entry" => some .desk
  | "graphql" => some .graph
  | "tex" | "latex" => some .tex
  | "xml" => some .xml
  | "plaintext" | "text" | "plain" => some .plain
  | _ => none

private def coreRun (k : CoreKind) (xs : Chars) :=
  match k with
  | .json => scan jsonStep [] xs
  | .csv => scan csvStep false xs
  | .ini => scan iniStep () xs
  | .toml => scan tomlStep () xs
  | .diff => diffLex xs
  | .yaml => scan yamlStep (true,false) xs
  | .sql d => scan (sqlStep d) () xs
  | .css => cssLex xs
  | .props => scan propsStep () xs
  | .sysd => scan systemStep false xs
  | .desk => scan desktopStep () xs
  | .graph => scan graphStep false xs
  | .tex => scan texStep ("",false) xs
  | .xml => scan (htmlStep true (fun _ _ => [])) .root xs
  | .plain => if xs.isEmpty then [] else [⟨"Text",String.ofList xs⟩]

private def coreLex (lang : String) (xs : Chars) :=
  (coreKind lang).map (fun k => coreRun k xs)

private abbrev Resolver := String → String → Option (List Tok)
private def codeName (l : String) :=
  match l.toLower with
  | "javascript" | "js" => "JavaScript"
  | "python" | "py" | "py3" | "python3" => "Python"
  | "go" | "golang" => "Go"
  | "bash" | "shell" | "sh" => "Bash"
  | "c" => "C" | "cpp" => "C++" | "cs" => "C#"
  | "java" => "Java" | "rs" | "rust" => "Rust"
  | "ts" | "typescript" => "TypeScript" | "rb" | "ruby" => "Ruby"
  | "php" => "PHP" | "csharp" => "C#" | "kotlin" => "Kotlin"
  | _ => l

private def basicEmbed (resolve : Resolver) : Embed := fun l xs =>
  let n := xs.length
  let canon := codeName l
  let built := fun _ : Unit =>
    match canon with
    | "JavaScript" => scan jsStep ([],true) xs
    | "Python" => scan pyStep [] xs
    | "Go" => scan goStep () xs
    | "Bash" => scan shStep false xs
    | _ => [⟨"Text",String.ofList xs⟩]
  match coreLex l xs with
  | some ts => boundedPieces ts n
  | none =>
    let s := String.ofList xs
    match (resolve canon s).orElse (fun _ => if canon == l then none else resolve l s) with
    | some ts => boundedPieces ts n
    | none => boundedPieces (built ()) n

private inductive FormatKind | core (k : CoreKind) | html | md | http
private def formatKind (lang : String) : Option FormatKind :=
  match lang.toLower with
  | "markdown" | "md" | "mkd" => some .md
  | "html" => some .html
  | "http" => some .http
  | _ => (coreKind lang).map .core

/-- Recognized language names are a property of the dispatch table, not the input. -/
def supports (lang : String) := (formatKind lang).isSome

private def render (resolve : Resolver) (k : FormatKind) (xs : Chars) :=
  let embed := fun l cs =>
    if l.toLower == "html" then boundedPieces (scan (htmlStep false (basicEmbed resolve)) .root cs) cs.length
    else basicEmbed resolve l cs
  match k with
  | .md => scan (mdStep embed) (true,false,false) xs
  | .http => scan (httpStep embed) .start xs
  | .html => scan (htmlStep false (basicEmbed resolve)) .root xs
  | .core c => coreRun c xs

/-- Data/markup lexers with an optional external resolver for languages embedded
in Markdown fences or HTML script elements. Returned tokens need not be coalesced. -/
def lexWith (resolve : String → String → Option (List Tok)) (lang src : String) : Option (List Tok) :=
  (formatKind lang).map (fun k => render resolve k (lexInput lang src))

def lex (lang src : String) : Option (List Tok) := lexWith (fun _ _ => none) lang src

theorem lex_recognizes (lang src : String) : (lex lang src).isSome = supports lang := by
  unfold lex lexWith supports
  cases formatKind lang <;> rfl

private theorem core_covers (k : CoreKind) (xs : Chars) :
    spelling (coreRun k xs) = xs := by
  cases k <;> first | apply scan_conserves | cases xs <;> simp [coreRun,spelling]

private theorem render_covers (r : Resolver) (k : FormatKind) (xs : Chars) :
    spelling (render r k xs) = xs := by
  cases k <;> first | apply core_covers | apply scan_conserves

/-- Even a custom resolver cannot drop, duplicate, or reorder source characters. -/
theorem lexWith_covers (resolve : String → String → Option (List Tok)) (lang src : String)
    (ts : List Tok) (h : lexWith resolve lang src = some ts) : spelling ts = lexInput lang src := by
  unfold lexWith at h
  cases he : formatKind lang with
  | none => simp [he] at h
  | some k =>
    simp [he] at h
    subst ts
    apply render_covers

theorem lex_covers (lang src : String) (ts : List Tok) (h : lex lang src = some ts) :
    spelling ts = lexInput lang src := lexWith_covers _ _ _ _ h

private def mergeAdd (acc : List Tok) (t : Tok) : List Tok :=
  if t.val.isEmpty then acc else
    match acc with
    | x :: xs => if x.kind == t.kind then {x with val := x.val ++ t.val} :: xs else t :: acc
    | [] => [t]

private theorem mergeAdd_spelling (acc : List Tok) (t : Tok) :
    spelling (mergeAdd acc t).reverse = spelling acc.reverse ++ t.val.toList := by
  unfold mergeAdd
  split
  next h =>
    have hv : t.val = "" := by simpa using h
    simp [hv]
  next =>
    cases acc with
    | nil => simp [spelling]
    | cons x xs =>
      by_cases h : x.kind = t.kind <;> simp [h, spelling, List.append_assoc]

private theorem mergeFold_spelling (acc ts : List Tok) :
    spelling (ts.foldl mergeAdd acc).reverse = spelling acc.reverse ++ spelling ts := by
  induction ts generalizing acc with
  | nil => simp [spelling]
  | cons t ts ih =>
    rw [List.foldl_cons, ih, mergeAdd_spelling]
    simp [spelling, List.append_assoc]

theorem merge_spelling (ts : List Tok) : spelling (mergeTokens ts) = spelling ts :=
  mergeFold_spelling [] ts

end Chrom.Data

