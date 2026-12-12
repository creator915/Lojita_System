import Ts.Types
import Ts.Format
namespace Ts.Emit
open Ts.Types

-- Flatten the lexical vocabulary of a single production, retaining the
-- visible symbol of each token even when its DFA is anonymous.
structure Token where
  id : String
  name : String
  value : String := ""
  pattern : Bool := false
  named : Bool := false
  visible : Bool := true
  deriving Inhabited

def eof : Token := {id := "ts_builtin_sym_end",name := "end",visible := false,named := true}

def mnemonic (x : Char) : String :=
  match x with
  | '+' => "PLUS" | '-' => "DASH" | '*' => "STAR" | '/' => "SLASH" | '\\' => "BSLASH"
  | '(' => "LPAREN" | ')' => "RPAREN" | '[' => "LBRACK" | ']' => "RBRACK"
  | '{' => "LBRACE" | '}' => "RBRACE" | '\n' => "LF" | ' ' => "SPACE" | '\t' => "TAB"
  | '.' => "DOT" | ',' => "COMMA" | ':' => "COLON" | ';' => "SEMI" | '=' => "EQ"
  | '!' => "BANG" | '<' => "LT" | '>' => "GT" | '%' => "PERCENT" | '#' => "POUND"
  | '&' => "AMP" | '|' => "PIPE" | '"' => "DQUOTE" | '\'' => "SQUOTE" | '?' => "QMARK"
  | '$' => "DOLLAR" | '@' => "AT" | '^' => "CARET" | '`' => "BQUOTE" | '~' => "TILDE"
  | _ => "u" ++ toString x.toNat

def ident (s : String) : String := s.toList.foldl (fun a x =>
  if x == ' ' && s.length > 1 then a else if x.isAlphanum || x == '_' then a.push x else (if a == "" then "" else a ++ "_") ++ mnemonic x) ""

def token (root : String) (rules : J) (n : Nat) (spec : J) : Token :=
  let name := spec.string "name"
  let direct := spec.string "type" != "SYMBOL"
  let field := if direct then spec else rules.get name
  let field := if field.has "content" then field.get "content" else field
  let value := field.string "value"
  let pat := field.string "type" == "PATTERN"
  if !direct then ⟨"sym_" ++ ident name,name,value,pat,true,!name.startsWith "_"⟩
  else if pat then
    let aux := root ++ "_token" ++ toString n
    ⟨"aux_sym_" ++ ident aux,aux,value,true,false,false⟩
  else ⟨"anon_sym_" ++ ident value,value,value,false,false,true⟩

structure Grammar where
  name : String
  root : Token
  tokens : List Token
  sequence : List Token
  repeated : Bool
  optional : Bool
  skipSpace : Bool
  more : List Token := []
  size : Nat := 0
  longest : Nat := 0

def Grammar.repeatToken (g : Grammar) : Token :=
  let name := g.root.name ++ "_repeat1"
  {id := "aux_sym_" ++ ident name,name,visible := false}

def Grammar.symbols (g : Grammar) := eof :: g.tokens ++ [g.root] ++ g.more ++ if g.repeated then [g.repeatToken] else []
def Grammar.states (g : Grammar) := if g.size > 0 then g.size else if g.repeated then 5 else 3 + g.sequence.length
def Grammar.large (g : Grammar) := if g.size > 0 then g.size else if g.repeated then 4 else 2
def Grammar.width (g : Grammar) := if g.longest > 0 then g.longest else if g.repeated then 2 else max 1 g.sequence.length

def parts (j : J) := (j.get "members").items
def kind (j : J) := j.string "type"

def analyze (g : J) (root : String) : Grammar := Id.run do
  let rules := g.get "rules"
  let r := rules.get root
  let rep := ["REPEAT","REPEAT1"].contains (kind r)
  let body := if rep then r.get "content" else r
  let opts := if ["SEQ","CHOICE"].contains (kind body) then parts body else [body]
  let mut tokens : List Token := []
  let mut seq := []
  let mut index := 1
  for it in opts do
    if kind it == "BLANK" then continue
    let t := token root rules index it
    if t.pattern && !t.named then index := index + 1
    if !(tokens.any (·.id == t.id)) then tokens := tokens ++ [t]
    seq := seq ++ [t]
  let start : Token := {id := "sym_" ++ ident root,name := root,named := true}
  let ws := (g.get "extras").items.any (fun v => (v.string "value").contains "\\s")
  return ⟨g.string "name",start,tokens,if kind body == "SEQ" then seq else seq.take 1,
    rep,kind r == "REPEAT" || opts.any (fun o => kind o == "BLANK"),ws,[],0,0⟩

def indexed (i val : String) := "  [" ++ i ++ "] = " ++ val ++ ",\n"
def table (decl rows : String) := "static const " ++ decl ++ " = {\n" ++ rows ++ "};\n\n"
def each {α : Type} (xs : List α) (f : α → String) := String.join (xs.map f)

def preamble (g : Grammar) (abi : Nat) : String :=
  let defs := [("LANGUAGE_VERSION",abi),("STATE_COUNT",g.states),("LARGE_STATE_COUNT",g.large),
    ("SYMBOL_COUNT",g.symbols.length),("ALIAS_COUNT",0),("TOKEN_COUNT",g.tokens.length+1),
    ("EXTERNAL_TOKEN_COUNT",0),("FIELD_COUNT",0),("MAX_ALIAS_SEQUENCE_LENGTH",g.width),
    ("MAX_RESERVED_WORD_SET_SIZE",0),("PRODUCTION_ID_COUNT",1),("SUPERTYPE_COUNT",0)]
  Format.prologue ++ each defs (fun (k,n) => "#define " ++ k ++ " " ++ toString n ++ "\n") ++
  "\nenum ts_symbol_identifiers {\n" ++ each ((g.symbols.drop 1).zipIdx 1) (fun (t,i) =>
    "  " ++ t.id ++ " = " ++ toString i ++ ",\n") ++ "};\n\n" ++
  table "char * const ts_symbol_names[]" (each g.symbols fun t => indexed t.id (quote t.name)) ++
  table "TSSymbol ts_symbol_map[]" (each g.symbols fun t => indexed t.id t.id) ++
  table "TSSymbolMetadata ts_symbol_metadata[]" (each g.symbols fun t => indexed t.id
    ("{\n    .visible = " ++ toString t.visible ++ ",\n    .named = " ++ toString t.named ++ ",\n  }")) ++
  Format.aliases ++ table "TSStateId ts_primary_state_ids[STATE_COUNT]"
    (each (List.range g.states) fun i => indexed (toString i) (toString i))

def charVal (c : Char) :=
  "'" ++ (match c with
    | '\t' => "\\t" | '\n' => "\\n" | '\r' => "\\r" | '\\' => "\\\\" | '\'' => "\\'"
    | _ => String.singleton c) ++ "'"

def ranges : Chars → List (Char × Char)
  | x::'-'::y::xs => (x,y)::ranges xs
  | x::xs => (x,x)::ranges xs
  | [] => []

def condition (chars : Chars) :=
  let spans := (ranges chars).mergeSort fun a b => a.1 ≤ b.1
  String.intercalate " ||\n          " (spans.map fun (a,b) =>
    if a == b then "lookahead == " ++ charVal a
    else "(" ++ charVal a ++ " <= lookahead && lookahead <= " ++ charVal b ++ ")")

def classCond (pat : String) (looping : Bool) : String :=
  let p := ((pat.replace "\\d" "[0-9]").replace "\\w" "[a-zA-Z_0-9]")
  let groups := ((p.splitOn "[").drop 1).map fun s => s.toList.takeWhile (· != ']')
  let group := if looping then groups.getLast? else groups.head?
  if looping && !(p.endsWith "+" || p.endsWith "*") then ""
  else match group with
    | some cs => condition cs
    | none => if p == "." then "lookahead != '\\n'" else condition (p.toList.take 1)

def testChar (cond : String) (dest : Nat) :=
  if cond == "" then "" else "      if (" ++ cond ++ ") ADVANCE(" ++ toString dest ++ ");\n"

def lexCase (i : Nat) (s : String) := "    case " ++ toString i ++ ":\n" ++ s ++ "      END_STATE();\n"
def accept (t : Token) := "      ACCEPT_TOKEN(" ++ t.id ++ ");\n"

def needsMode (g : Grammar) : Bool := Id.run do
  if g.size != 0 || g.sequence.length != 2 then return false
  let [a,b] := g.tokens | return false
  if a.pattern || !b.pattern then return false
  let some x := a.value.toList.head? | return false
  let p := (b.value.replace "\\d" "[0-9]").replace "\\w" "[0-9A-Za-z_]"
  return (ranges ((p.toList.drop 1).takeWhile (· != ']'))).any (fun (lo,hi) => lo ≤ x && x ≤ hi)

def lexer (g : Grammar) (abi : Nat) : String := Id.run do
  let mut mids : List (Nat × Nat × Char) := []
  for (t,i) in g.tokens.zipIdx do
    if !t.pattern then
      for (x,j) in (t.value.toList.zipIdx.drop 1) do mids := (i,j,x)::mids
  mids := mids.mergeSort fun a b => a.2.2 ≤ b.2.2
  let alt := needsMode g
  let base := mids.length + (if alt then 2 else 1)
  let next := fun i j =>
    let k := mids.findIdx (fun a => a.1 == i && a.2.1 == j+1)
    if k == mids.length then base + 1 + i else k+1
  let mut first := (if g.tokens.isEmpty then accept eof else "") ++ testChar "eof" base
  let pairs := g.tokens.zipIdx
  for (t,i) in pairs.mergeSort (fun a b => a.1.value ≤ b.1.value) do
    if !t.pattern then first := first ++ testChar (condition (t.value.toList.take 1)) (next i 0)
  let skip := if !g.skipSpace then "" else "      if (('\\t' <= lookahead && lookahead <= '\\r') ||\n          lookahead == ' ') SKIP(0);\n"
  first := first ++ skip
  let mut second := skip.replace "SKIP(0)" ("SKIP(" ++ toString (base-1) ++ ")")
  for (t,i) in pairs do
    if t.pattern then
      if alt then second := second ++ testChar (classCond t.value false) (next i 0)
      else first := first ++ testChar (classCond t.value false) (next i 0)
  let mut lex := "static bool ts_lex(TSLexer *lexer, TSStateId state) {\n  START_LEXER();\n  eof = lexer->eof(lexer);\n  switch (state) {\n" ++ lexCase 0 first
  for ((i,j,x),k) in mids.zipIdx 1 do lex := lex ++ lexCase k (testChar (condition [x]) (next i j))
  if alt then lex := lex ++ lexCase (base-1) second
  lex := lex ++ lexCase base (accept eof)
  for (t,i) in pairs do
    let k := base+1+i
    let cont := if t.pattern then testChar (classCond t.value true) k else ""
    lex := lex ++ lexCase k (accept t ++ cont)
  let mode := if abi == 15 then "TSLexerMode" else "TSLexMode"
  return lex ++ "    default:\n      return false;\n  }\n}\n\n" ++ table (mode ++ " ts_lex_modes[STATE_COUNT]")
    (each (List.range g.states) fun i => indexed (toString i) ("{.lex_state = " ++ toString (if i == 2 && alt then base-1 else 0) ++ "}"))

def actionEntry (i n : Nat) (s : String) :=
  indexed (toString i) ("{.entry = {.count = " ++ toString n ++ ", .reusable = " ++
    toString (decide (i > 1)) ++ "}}" ++ (if s.isEmpty then "" else ", " ++ s))

def reduce (t : Token) (n : Nat) := "REDUCE(" ++ t.id ++ ", " ++ toString n ++ ", 0, 0)"
def state (n : Nat) := "STATE(" ++ toString n ++ ")"
def act (n : Nat) := "ACTIONS(" ++ toString n ++ ")"
def entry (t : Token) (a : String) := "  " ++ indexed t.id a
def row (i : Nat) (s : String) := indexed (state i) ("{\n" ++ s ++ "  }")
def shifts (tokens : List Token) (a : Nat) := each tokens fun t => entry t (act a)

-- State 0 recovers, 1 starts the parse and 3 (or 4 for a repeated
-- production) is the accepting state. Single-entry rows go in the compact
-- table. A repetition can either fold or shift at its recursive boundary.
def parseTables (g : Grammar) : String := Id.run do
  let mut big := row 0 (shifts (eof::(if needsMode g then g.tokens.take 1 else g.tokens)) 1)
  let mut small : List (Token × Nat) := []
  let mut actions := actionEntry 0 0 "" ++ actionEntry 1 1 "RECOVER()"
  let opt := g.optional || g.tokens.isEmpty
  let offset := if opt then 5 else 3
  let empty := if opt then entry eof (act 3) else ""
  if opt then actions := actions ++ actionEntry 3 1 (reduce g.root 0)
  if g.repeated then
    let rep := g.repeatToken
    big := big ++ row 1 (entry g.root (state 4) ++ entry rep (state 2) ++ empty ++ shifts g.tokens offset)
    for i in [2,3] do
      let idx := offset+2+4*(i-2)
      big := big ++ row i (entry rep (state 3) ++ entry eof (act idx) ++ shifts g.tokens (idx+2))
    actions := actions ++ actionEntry offset 1 "SHIFT(2)" ++ actionEntry (offset+2) 1 (reduce g.root 1) ++
      actionEntry (offset+4) 1 "SHIFT(3)" ++ actionEntry (offset+6) 1 (reduce rep 2) ++
      actionEntry (offset+8) 2 (reduce rep 2 ++ ", SHIFT_REPEAT(3)") ++ actionEntry (offset+11) 1 " ACCEPT_INPUT()"
    small := [(eof,offset+11)]
  else if g.tokens.isEmpty then
    big := big ++ row 1 (entry g.root (state 2) ++ empty)
    small := [(eof,5)]
    actions := actions ++ actionEntry 5 1 " ACCEPT_INPUT()"
  else
    let len := g.sequence.length
    let start := if len == 1 then g.tokens else g.sequence.take 1
    big := big ++ row 1 (entry g.root (state 3) ++ empty ++ shifts start offset)
    actions := actions ++ actionEntry offset 1 "SHIFT(2)"
    for k in [:len+1] do
      let idx := offset + 2*(k+1)
      let pos := max 1 k
      if k == 1 then
        actions := actions ++ actionEntry idx 1 " ACCEPT_INPUT()"
        small := small ++ [(eof,idx)]
      else if pos >= len then
        actions := actions ++ actionEntry idx 1 (reduce g.root len)
        small := small ++ [(eof,idx)]
      else
        actions := actions ++ actionEntry idx 1 ("SHIFT(" ++ toString (pos+3) ++ ")")
        small := small ++ [(g.sequence[pos]?.getD eof,idx)]
  let compact := each small.zipIdx fun ((t,a),i) =>
    indexed (toString (4*i)) "1" ++ "    " ++ act a ++ ", 1,\n      " ++ t.id ++ ",\n"
  let rows := each (List.range small.length) fun i => indexed ("SMALL_" ++ state (g.large+i)) (toString (4*i))
  return table "uint16_t ts_parse_table[LARGE_STATE_COUNT][SYMBOL_COUNT]" big ++
    table "uint16_t ts_small_parse_table[]" compact ++ table "uint32_t ts_small_parse_table_map[]" rows ++
    table "TSParseActionEntry ts_parse_actions[]" actions

def entryPoint (g : Grammar) (abi : Nat) (version : String) : String :=
  let parts := version.splitOn "."
  let metaFields := each ["major","minor","patch"].zipIdx fun (k,i) =>
    "      ." ++ k ++ "_version = " ++ toString (((parts[i]?.getD "").toNat?).getD 0) ++ ",\n"
  let body := if abi == 15 then Format.entryBody ++ "    .name = " ++ quote g.name ++
    ",\n    .max_reserved_word_set_size = 0,\n    .metadata = {\n" ++ metaFields ++ "    },\n"
    else Format.entryBody.replace "    .supertype_count = SUPERTYPE_COUNT,\n" ""
  Format.entryStart ++ (g.name.replace "-" "_") ++ body ++ Format.entryEnd

def render (g : Grammar) (abi : Nat) (version : String) := preamble g abi ++ lexer g abi ++ parseTables g ++ entryPoint g abi version

def generate (c : Ctx) (g : J) (root dir : String) (abi : Nat) : Assoc :=
  let grammar := analyze g root
  let version := (((c.json "tree-sitter.json").getD .null).get "metadata").string "version"
  let output := render grammar abi version
  (join dir "parser.c",output) :: Format.headers.map fun (p,s) => (join (join dir "tree_sitter") p,s)

def report (c : Ctx) (g : Grammar) : String := Id.run do
  let mut log := ""
  let root := g.root.name
  let aux := g.repeatToken.name
  if c.has "log" then
    for t in g.tokens do
      log := log ++ "error recovery - token " ++ t.name ++ " has no conflicts\nerror recovery - include token " ++ t.name ++ "\n"
    let ts := g.tokens.map fun t => quote t.name
    log := log ++ each [ts ++ ts,ts] fun xs => "entry point state: 0, tokens: [" ++ String.intercalate ", " xs ++ "]\n"
  if c.has "report-states-for-rule" then
    if g.repeated then log := log ++ aux ++ "\t2\n" ++ root ++ indent (aux.length-root.length) ++ "\t1\n"
    else log := log ++ root ++ "\t" ++ toString g.sequence.length ++ "\n"
    log := log ++ "\n"
    if c.get "report-states-for-rule" == root then
      let symbol := if g.repeated then aux else (g.tokens.headD eof).name
      log := log ++ "state index: 2\nstate id: " ++ (if g.repeated then "4" else "2") ++ "\nsymbol sequence: " ++ symbol ++
        "\n\nitems:\n" ++ root ++ " → " ++ symbol ++ " •\t[" ++ root ++ "]\n"
      if g.repeated then log := log ++ aux ++ " → " ++ aux ++ " • " ++ aux ++ "\t[" ++
        String.intercalate ", " (g.tokens.map (·.name) ++ [root]) ++ "]\n"
      log := log ++ "\n"
  return log

end Ts.Emit
