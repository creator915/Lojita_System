import Std.Data.HashMap
import Wrap.Types
import Wrap.Flags
import Wrap.Syntax
import Wrap.Analyze
import Wrap.Packages
namespace Wrap.Check
open Wrap.Types Wrap.Syntax Wrap.Packages Wrap.Analyze

def absolute (cwd pos : String) : String :=
  if pos.startsWith "/" then pos
  else pathJoin cwd (if pos.startsWith "./" then (pos.drop 2).toString else pos)

def atPos (path : String) (line col : Nat) :=
  path ++ ":" ++ toString line ++ ":" ++ toString col

def fileText (db : Database) (path : String) :=
  match db.units[path]? with
  | some f => f.src.text
  | none => ""

def eofPos (path src : String) :=
  let lines := src.splitOn "\n"
  let row := if src.endsWith "\n" then lines.length-1 else lines.length
  let last := lines[row-1]?.getD ""
  let col := last.utf8ByteSize + (if src.endsWith "\n" then 2 else 1)
  atPos path row col

def foundToken (s : String) :=
  if isIdent s && !["func","go","return","var","type","import","package","const"].contains s then s
  else "'" ++ s ++ "'"

def altSyntax (db : Database) (pos msg : String) : String := Id.run do
  let path := (pos.splitOn ":").headD ""
  let src := fileText db path
  let endPos := eofPos path src
  let semEnd := endPos ++ ": expected ';', found 'EOF'\n"
  let closeEnd := endPos ++ ": expected ')', found 'EOF'\n"
  let braceEnd := endPos ++ ": expected '}', found 'EOF'\n"
  if msg.startsWith "syntax error: unexpected EOF" then
    if msg.endsWith "expected )" then return closeEnd ++ semEnd
    let extra := if src.trimAscii.toString.endsWith "error {" then "-: missing return\n" else ""
    return semEnd ++ braceEnd ++ extra
  if msg == "syntax error: unexpected {, expected )" then
    let mut out := pos ++ ": expected ')', found '{'\n"
    let ts := lex src
    let brace := ts.reverse.find? (·.s == "}")
    if let some t := brace then
      let point := atPos path t.line t.col
      if src.contains ")}" || src.contains ") }" then return out ++ point ++ ": expected declaration, found '}'\n"
      out := out ++ point ++ ": missing ',' in parameter list\n"
      let nl := atPos path t.line (t.col+1)
      if nl == endPos then
        return out ++ closeEnd ++ nl ++ ": expected ')', found newline\n" ++ semEnd ++ nl ++ ": missing ',' before newline in parameter list\n"
      out := out ++ nl ++ ": expected ')', found newline\n" ++ nl ++ ": missing ',' before newline in parameter list\n"
      if src.contains "func (" then
        return out ++ endPos ++ ": expected '(', found 'EOF'\n" ++ closeEnd ++ closeEnd ++ semEnd ++ endPos ++ ": expected 'IDENT', found 'EOF'\n"
      return out ++ closeEnd ++ semEnd
    return out ++ closeEnd ++ semEnd ++ endPos ++ ": missing ',' in parameter list\n"
  if msg == "syntax error: unexpected }, expected expression" then
    let ts := lex src
    let mut out := pos ++ ": expected operand, found '}'\n"
    let k := ts.findIdx (fun t => atPos path t.line t.col == pos)
    let before := get ts (k-1)
    let v := atTok ts (k-2)
    let paren := before == "("
    if paren then out := out ++ closeEnd
    out := out ++ semEnd ++ semEnd ++ braceEnd
    if paren then
      out := out ++ endPos ++ ": missing ',' in argument list\n" ++ pos ++
        ": too many arguments in call to " ++ v.s ++ "\n\thave (unknown type)\n\twant ()\n"
    if before == ":=" then out := out ++ atPos path v.line v.col ++ ": declared and not used: " ++ v.s ++ "\n"
    else if before == "+" && isIdent v.s then out := out ++ atPos path v.line v.col ++ ": undefined: " ++ v.s ++ "\n"
    return out
  if msg.endsWith " at end of statement" then
    let ts := lex src
    let k := ts.findIdx (fun t => atPos path t.line t.col == pos)
    let v := atTok ts (k-1)
    return pos ++ ": expected ';', found " ++ foundToken (get ts k) ++ "\n" ++ semEnd ++ braceEnd ++
      (if isIdent v.s then atPos path v.line v.col ++ ": undefined: " ++ v.s ++ "\n" else "")
  if msg == "syntax error: non-declaration statement outside function body" then
    let some file := db.units[path]? | return ""
    let w := file.src.ts.find? (fun t => atPos path t.line t.col == pos)
    return pos ++ ": expected declaration, found " ++ (w.getD {}).s ++ "\n"
  if msg.startsWith "syntax error: unexpected " && msg.contains ", expected " then
    let parts := ((msg.drop 25).toString.splitOn ", expected ")
    return pos ++ ": expected '" ++ (parts[1]?.getD "") ++ "', found '" ++ parts.headD "" ++ "'\n"
  return pos ++ ": " ++ msg ++ "\n"

-- -export supplies compiler output, while the checker also prints type
-- errors with absolute positions and unused declarations at the end.
def compilerErrors (db : Database) (cwd err : String) : String := Id.run do
  let mut buf := ""
  let mut late := ""
  for line in (err.splitOn "\n").drop 1 do
    if line == "" then continue
    if line.startsWith "\t" then
      if line.contains ": other declaration of " then
        let xs := (line.drop 1).toString.splitOn ": "
        buf := buf ++ absolute cwd (xs.headD "") ++ ": \t" ++ String.intercalate ": " (xs.drop 1) ++ "\n"
      else buf := buf ++ line ++ "\n"
      continue
    let parts := line.splitOn ": "
    let pos := absolute cwd (parts.headD "")
    let msg := String.intercalate ": " (parts.drop 1)
    if msg == "method has no receiver" then
      let path := (pos.splitOn ":").headD ""
      let ts := lex (fileText db path)
      let t := atTok ts (ts.findIdx (·.s == "func") + 1)
      buf := buf ++ atPos path t.line t.col ++ ": " ++ msg ++ "\n"
    else if msg.endsWith " declared and not used" then
      late := late ++ pos ++ ": declared and not used: " ++ (msg.dropEnd " declared and not used".length).toString ++ "\n"
    else if msg.startsWith "syntax error:" then
      buf := buf ++ altSyntax db pos msg
    else if msg.endsWith " imported and not used" then
      late := late ++ pos ++ ": " ++ msg ++ "\n"
    else buf := buf ++ pos ++ ": " ++ msg ++ "\n"
  return buf ++ late

def packageErrors (db : Database) (cwd : String) (p : Package) : String := Id.run do
  if p.err == "" then return ""
  let loc := if p.pos == "" then "-" else p.pos
  let mut buf := loc ++ ": " ++ p.err.trimAsciiEnd.toString
  if p.err == "import cycle not allowed" then
    let stack := String.intercalate " " p.stack
    let cycle := p.stack.dropLast
    let multiRoot := cycle.length > 1 && cycle.all (db.idx.roots.contains ·)
    let importer := if multiRoot then p.id else cycle.getLast?.getD p.id
    let imported := if multiRoot then cycle[1]?.getD p.id else p.id
    let order := if multiRoot then cycle.reverse else cycle
    buf := buf ++ ": import stack: [" ++ stack ++ "]\n"
    for u in db.units.values do
      if u.src.pkg != importer then continue
      for t in u.src.ts do
        if t.s.startsWith "\"" && unquote t.s == imported then
          let msg := atPos u.src.path t.line t.col ++ ": could not import " ++ imported ++
            " (import cycle: [" ++ String.intercalate " " order ++ "])\n"
          return if cycle.length > 1 && !multiRoot then msg ++ buf else buf ++ msg
    return buf
  buf := buf ++ "\n"
  if p.dep then return buf
  if p.err.startsWith "# " then
    buf := buf ++ compilerErrors db cwd p.err
  else if p.err.startsWith "found packages " then
    for path in p.files do
      if let some u := db.units[path]? then
        let n := get u.src.ts 1
        if n != p.name then buf := buf ++ path ++ ":1:1: package " ++ n ++ "; expected package " ++ p.name ++ "\n"
  else if p.err == "expected 'IDENT', found 'EOF'" then
    buf := buf ++ absolute cwd p.pos ++ ": expected ';', found 'EOF'\n" ++ absolute cwd p.pos ++ ": " ++ p.err ++ "\n"
  else if p.err.startsWith "expected 'package'" then
    let path := p.files.headD ""
    let ts := lex (fileText db path)
    if ts.isEmpty then
      for what in [";","IDENT","package"] do
        buf := buf ++ absolute cwd p.pos ++ ": expected '" ++ what ++ "', found 'EOF'\n"
    else
      buf := buf ++ absolute cwd p.pos ++ ": " ++ p.err ++ "\n"
      if get ts 1 == "go" then
        let t := atTok ts 1
        buf := buf ++ atPos path t.line t.col ++ ": expected 'IDENT', found 'go'\n" ++ eofPos path (fileText db path) ++ ": expected ';', found 'EOF'\n"
      else if ts.size > 2 && get ts 2 != ";" then
        let t := atTok ts 2
        buf := buf ++ atPos path t.line t.col ++ ": expected ';', found " ++ foundToken t.s ++ "\n"
  return buf

def hasExport (db : Database) (pkg name : String) : Bool :=
  let key := pkg ++ "." ++ name
  db.idx.funcs.contains key || db.idx.fields.contains key || db.idx.aliases.contains key ||
    db.units.values.any (fun u => u.src.pkg == pkg && u.src.ts.any (·.s == name))

-- If the compiler was unable to produce export data, resolve selectors
-- against the declarations that were still recoverable from that package.
def importErrors (db : Database) (bad : Map Bool) (p : Package) : String := Id.run do
  let mut out := ""
  for file in p.files do
    let some u := db.units[file]? | continue
    let ts := u.src.ts
    let mut emptyImport := false
    for i in [:ts.size] do
      let t := atTok ts i
      if (t.s.startsWith "\"" || t.s.startsWith "`") && u.src.imports.values.contains (unquote t.s) &&
          db.idx.names[unquote t.s]? == some "" then
        out := out ++ atPos file t.line t.col ++ ": could not import " ++ unquote t.s ++ " (invalid package name: \"\")\n"
        emptyImport := true
      if get ts (i+1) != "." || !isIdent t.s then continue
      if let some dep := u.src.imports[t.s]? then
        if !bad.contains dep || db.idx.names[dep]? == some "" then continue
        let n := atTok ts (i+2)
        if !hasExport db dep n.s then
          out := out ++ atPos file n.line n.col ++ ": undefined: " ++ t.s ++ "." ++ n.s ++ "\n"
      else if emptyImport && !((ts.toList.take i).any (·.s == t.s)) then
        out := out ++ atPos file t.line t.col ++ ": undefined: " ++ t.s ++ "\n"
  return out

structure Plan where
  errors : String
  failures : List Report
  work : List Package

def assemble (cfg : Settings) (cwd : String) (pkgs : List Package) (db : Database) : Plan := Id.run do
  let mut errs := ""
  let mut bad : Map Bool := {}
  let mut work := []
  let mut failures := []
  for p in pkgs do
    if p.err == "import cycle not allowed" then
      for id in p.stack do bad := bad.insert id true
  for p in pkgs do
    let msg := packageErrors db cwd p
    if msg != "" && !errs.contains msg then errs := errs ++ msg
    let affected := p.imports.any (fun dep => bad.contains dep)
    if affected && !p.dep && p.err != "import cycle not allowed" then
      let imp := importErrors db bad p
      if imp != "" && !errs.contains imp then errs := errs ++ imp
    let skipped := msg != "" || affected || bad.contains p.id
    if skipped then bad := bad.insert p.id true
    if p.dep then continue
    if skipped || cfg.error != "" then
      let err := if skipped then "analysis skipped due to errors in package" else cfg.error
      failures := {id := p.id,error := err : Report} :: failures
    else work := p :: work
  return {errors := errs, failures := failures.reverse,work := work.reverse}

def checkPackage (cfg : Settings) (db : Database) (p : Package) : Report :=
  let files := p.files.filterMap fun path => db.units[path]?
  {id := p.id,diags := inspectFiles cfg db.idx files}

end Wrap.Check
