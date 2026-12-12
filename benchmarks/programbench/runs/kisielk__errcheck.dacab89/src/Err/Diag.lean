import Err.Types
import Err.Eff
import Err.Load
import Err.Lex
import Err.Go
import LojitaCtx.Posix.Program
namespace Err.Diag
open Err.Types Err.Eff Err.Load Err.Lex LojitaCtx.Posix

def located (cwd line : String) : Option (String × String) := do
  let x :: y :: z :: rest := line.trimAscii.toString.splitOn ":" | none
  guard (y.toNat?.isSome && z.toNat?.isSome)
  let msg := (String.intercalate ":" rest).trimAscii.toString
  return (absolute cwd x ++ ":" ++ y ++ ":" ++ z ++ ": ",msg)

def coord (file : String) (t : Tok) : String :=
  file ++ ":" ++ toString t.line ++ ":" ++ toString t.col ++ ": "

def typeMessage (msg : String) : String :=
  let head := "invalid operation: cannot call non-function "
  if msg.startsWith head then
    let t := ((msg.splitOn "type ").getLast?.getD "").dropEnd 1
    (msg.replace head "invalid operation: cannot call ") ++ ": " ++ t.toString ++ " is not a function"
  else (msg.dropPrefix "invalid syntax tree: ").toString

def typeErrors (cwd report : String) (files : List (String × Tokens)) : List String := Id.run do
  let mut messages := []
  let mut later := []
  let mut last := ""
  for line in (report.splitOn "\n").drop 1 do
    if let some (pos,msg) := located cwd line then
      let pos := if msg.startsWith "not enough arguments in call" then
          match files.find? (fun x => pos.startsWith (x.1 ++ ":")) with
          | some (file,ts) => Id.run do
            let mut active := false
            for t in ts do
              if coord file t == pos then active := true
              if active && t.s == ")" then return coord file t
            return pos
          | none => pos
        else pos
      last := pos
      let msg := (msg.splitOn " (-lang was set").headD msg
      if msg.endsWith " declared and not used" then
        let name := (msg.splitOn " ").headD ""
        later := (pos ++ "declared and not used: " ++ name) :: later
      else if msg.contains " imported and not used" then later := (pos ++ msg) :: later
      else if !msg.startsWith "syntax error:" then
        messages := (pos ++ (if line.startsWith "\t" then "\t" else "") ++ typeMessage msg) :: messages
    else if line.startsWith "\t" && !last.isEmpty then
      if let msg::rest := messages then messages := (msg ++ "\n" ++ line) :: rest
  return messages.reverse ++ later.reverse

def missingImports (ps : List Pkg) (p : Pkg) : List Pkg :=
  ps.filter fun d =>
    (d.name.isEmpty && !d.err.isEmpty && p.imports.contains d.path) ||
    (p.err == "import cycle not allowed" && !d.dep && p.stack[1]? == some d.path)

def mismatched (p : Pkg) (ts : Tokens) (file : String) : List String :=
  let name := (ts[1]?.getD default).s
  if name == p.name then [] else
    [file ++ ":1:1: package " ++ name ++ "; expected package " ++ p.name]

def scanError (p : Pkg) (missing : List Pkg) (file : String) (ts : Tokens) : List String := Id.run do
  if p.err.startsWith "found packages" then return mismatched p ts file
  if missing.isEmpty then return []
  let mut msgs := []
  for t in ts do
    let w := ((t.s.drop 1).dropEnd 1).toString
    if t.s.startsWith "\"" || t.s.startsWith "\x60" then
      if missing.any (fun d => d.path == w) then
        let why := if p.err == "import cycle not allowed" then
            "import cycle: [" ++ String.intercalate " " (p.stack.drop 1) ++ "]"
          else "invalid package name: \"\""
        msgs := (coord file t ++ "could not import " ++ w ++ " (" ++ why ++ ")") :: msgs
        if w == p.path && p.name != (w.splitOn "/").getLast?.getD "" then
          for n in [2:ts.size] do
            if ts[n]!.s == p.name && ts[n+1]?.any (·.s == ".") then
              msgs := (coord file ts[n]! ++ "undefined: " ++ p.name) :: msgs
  return msgs.reverse

-- On a recoverable parse error Go also checks the expressions which
-- precede the broken statement. In particular a lone unknown name is
-- diagnosed separately from the missing statement separator.
def incompleteNames (parseErrs : List String) (file : String) (ts : Tokens) : List String := Id.run do
  let mut msgs := []
  for i in [1:ts.size] do
    if !isIdent ts[i]!.s || !isIdent ts[i-1]!.s then continue
    let old := ts[i-1]!
    if i < 2 || !["{",";",":"].contains ts[i-2]!.s then continue
    if Err.Go.builtin old.s || ["return","defer","go","if","switch","case","else","for","var",
        "break","continue","goto","const","type","chan","func","range","select"].contains old.s then continue
    if !(parseErrs.any (·.startsWith (coord file ts[i]! ++ "expected ';'"))) then continue
    if !(ts.extract 0 (i-1)).any (·.s == old.s) then
      msgs := (coord file old ++ "undefined: " ++ old.s) :: msgs
  return msgs.reverse

def moduleId (text : String) : String := Id.run do
  for l in text.splitOn "\n" do
    let fields := (l.trimAscii.toString.replace "\t" " ").splitOn " "
    if fields.head? == some "module" then return ((fields.drop 1).find? (!·.isEmpty)).getD ""
  return ""

def diagnose (cwd : String) (ps : List Pkg) :=
  let failPkg := (roots ps).find? fun p => !p.err.isEmpty || !(missingImports ps p).isEmpty
  branch <| match failPkg with
    | none => .inl (none : Option Output)
    | some p =>
      let first := (if p.pos.isEmpty then "-" else p.pos) ++ ": " ++ p.err
      let first := if p.err == "import cycle not allowed" then first ++ ": import stack: [" ++ String.intercalate " " p.stack ++ "]" else first
      let base := if p.err.isEmpty then [] else [first]
      let missing := missingImports ps p
      let needScan := !missing.isEmpty || p.err.startsWith "found packages" || p.err.contains "not enough arguments in call" || p.err.contains "at end of statement"
      let syntaxErr := !p.files.isEmpty && (p.err.contains "syntax error:" || !p.pos.isEmpty)
      if p.path.isEmpty then .inl (some (failure first))
      else .inr <| seqM (branch <| if p.id.startsWith (cwd ++ "/") then .inr (readSource "go.mod") else .inl "") fun modText =>
        let id := if (moduleId modText).isEmpty then p.id else moduleId modText ++ "/" ++ relative cwd p.id
        seqM (foldMch (if needScan then p.files else []) ([] : List (String × Tokens)) fun acc file =>
          (readSource file).map fun src => acc ++ [(file,lex src)]) fun files =>
          let scan := files.flatMap fun (file,ts) => scanError p missing file ts
          let extra := if p.err.startsWith "# " then typeErrors cwd p.err files else []
          branch <| if syntaxErr then
            .inr <| (capture "/usr/local/go/bin/gofmt" (["-e","-l","--"] ++ p.files)).map fun (_,out) =>
              let parseErrs := (out.splitOn "\n").filter fun line => (located cwd line).isSome
              let incomplete := files.flatMap fun (f,ts) => incompleteNames parseErrs f ts
              some (loadError id (base ++ parseErrs ++ scan ++ extra ++ incomplete))
          else
            .inl (some (loadError id (base ++ scan ++ extra)))

end Err.Diag
