import Tokei.Types
import Tokei.Catalog
namespace Tokei.Logging

open Tokei.Types

-- Track clap's *logical* indices, not the indices into argv. An option taking
-- a value consumes two slots even if its spelling was one argument (-c80).
private structure Matched where
  key : String
  fromDefault : Bool := false
  indices : List Nat := []          -- reversed
  groups : List (List String) := [] -- groups and their elements are reversed

private structure MatchState where
  rows : List Matched := []
  lastIndex : Nat := 0
  verbosity : Nat := 0
  needValue : Option String := none
  afterDashDash : Bool := false
  positionalRun : Bool := false

private def flags : List String := ["files", "hidden", "languages", "no_ignore",
  "no_ignore_parent", "no_ignore_dot", "no_ignore_vcs", "compact"]

private def shortKey : Char → String
  | 'c' => "columns"
  | 'e' => "exclude"
  | 'f' => "files"
  | 'i' => "file_input"
  | 'l' => "languages"
  | 'o' => "output"
  | 's' => "sort"
  | 'r' => "rsort"
  | 't' => "types"
  | 'C' => "compact"
  | 'n' => "num_format_style"
  | 'v' => "verbose"
  | c => String.singleton c

private def longKey : String → String
  | "input" => "file_input"
  | "num-format" => "num_format_style"
  | s => s.replace "-" "_"

private def putValue (st : MatchState) (k v : String) (fromDefault := false) : MatchState :=
  let idx := st.lastIndex + 1
  let row : Matched := { key := k, fromDefault, indices := [idx], groups := [[v]] }
  let rows := if k == "verbose" then
      (st.rows.filter (fun r => r.key != k)) ++ [row]
    else if st.rows.any (fun r => r.key == k) then
      st.rows.map fun r =>
        if r.key != k then r else
        let gs := match r.groups with
          | g :: gs => if k == "input" && st.positionalRun then (v :: g) :: gs else [v] :: g :: gs
          | [] => [[v]]
        { r with indices := idx :: r.indices, groups := gs }
    else st.rows ++ [row]
  { st with rows, lastIndex := idx, needValue := none, positionalRun := k == "input" }

private def startArg (st : MatchState) (k : String) : MatchState :=
  if k == "verbose" then
    let n := min 255 (st.verbosity + 1)
    { putValue st k (toString n) with verbosity := n }
  else if flags.contains k then putValue st k "true"
  else { st with lastIndex := st.lastIndex+1, positionalRun := false, needValue := some k }

private def shortArgs (st : MatchState) : List Char → MatchState
  | [] => st
  | c :: cs =>
    let k := shortKey c
    let st := startArg st k
    if st.needValue.isSome then
      match cs with
      | [] => st
      | '=' :: rest => putValue st k (String.ofList rest)
      | _ => putValue st k (String.ofList cs)
    else shortArgs st cs

private def takeArg (st : MatchState) (s : String) : MatchState :=
  if let some k := st.needValue then putValue st k s
  else if st.afterDashDash then putValue st "input" s
  else if s == "--" then { st with afterDashDash := true }
  else if s.startsWith "--" then
    match ((s.drop 2).toString.splitOn "=") with
    | [] => st
    | k :: vs =>
      let k := longKey k
      let st := startArg st k
      if st.needValue.isSome && !vs.isEmpty then putValue st k (String.intercalate "=" vs)
      else st
  else if s.startsWith "-" && s != "-" then shortArgs st (s.toList.drop 1)
  else putValue st "input" s

private def getMatches (args : List String) : List Matched :=
  let st := args.foldl takeArg {}
  (flags.foldl (fun s k => if s.rows.any (fun r => r.key == k) then s
    else putValue s k "false" true) st).rows

private def typeId (k : String) : String := "TypeId(0x" ++
  (if flags.contains k then "f4422d85a423c218b3f9e9b015b11d7e" else
   if k == "verbose" then "0596b48cc04376e64d5c788c2aa46bdb" else
   if k == "columns" then "763d199bccd319899208909ed1a860c6" else
   if k == "output" then "b5f22e91b00a3ffc573ceb332daf8ef6" else
   "7d54b28a304218f7aa81a43f436c5c9c") ++ ")"

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48+n else 87+n)

private def hexDigits : Nat → Nat → String
  | 0, _ => ""
  | fuel+1, n => (if n < 16 then "" else hexDigits fuel (n/16)) ++ String.singleton (hexDigit (n%16))

private def invisible (u : Nat) : Bool := u < 32 || (u >= 127 && u <= 160) ||
  u == 0xad || (u >= 0x300 && u <= 0x36f) || (u >= 0x2000 && u <= 0x200f) ||
  (u >= 0x2028 && u <= 0x202f) || (u >= 0x2060 && u <= 0x206f) || u == 0xfeff

private def debugQuote (os : Bool) (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    match c with
    | '\t' => "\\t" | '\n' => "\\n" | '\r' => "\\r" | '"' => "\\\""
    | '\\' => "\\\\" | '\'' => if os then "\\'" else "'"
    | _ =>
      if c.toNat == 0 then "\\0"
      else if invisible c.toNat then "\\u{" ++ hexDigits 6 c.toNat ++ "}"
      else String.singleton c) ++ "\""

-- Pretty-value builders. The enclosing logger adds one indentation level to
-- continuations, which is why the outer record starts at depth 1.
private abbrev Doc := Nat → String

private def atom (s : String) : Doc := fun _ => s
private def indent (n : Nat) := String.ofList (List.replicate (4*n) ' ')

private def block (op cl : String) (xs : List Doc) : Doc := fun n =>
  if xs.isEmpty then op ++ cl else
  op ++ "\n" ++ String.join (xs.map fun f => indent (n+1) ++ f (n+1) ++ ",\n") ++ indent n ++ cl

private def keyVal (k : String) (v : Doc) : Doc := fun n => k ++ ": " ++ v n
private def arr (xs : List Doc) : Doc := block "[" "]" xs
private def newtype (k : String) (x : Doc) : Doc := block (k ++ "(") ")" [x]
private def record (s : String) (fields : List (String × Doc)) : Doc :=
  block (s ++ " {") "}" (fields.map fun (k,v) => keyVal k v)
private def optDoc (x : Option Doc) : Doc :=
  match x with
  | none => atom "None"
  | some v => newtype "Some" v

private def matchedDoc (r : Matched) : Doc :=
  let tid := atom (typeId r.key)
  let gs := r.groups.reverse.map List.reverse
  record "MatchedArg" [
    ("source", newtype "Some" (atom (if r.fromDefault then "DefaultValue" else "CommandLine"))),
    ("indices", arr (r.indices.reverse.map (fun n => atom (toString n)))),
    ("type_id", newtype "Some" tid),
    ("vals", arr (gs.map fun g => arr (g.map fun _ => record "AnyValue" [("inner", tid)]))),
    ("raw_vals", arr (gs.map fun g => arr (g.map fun s => atom (debugQuote true s)))),
    ("ignore_case", atom (toString (["rsort", "sort", "streaming"].contains r.key))) ]

private def langEnums : List (String × String) :=
  [("ABAP", "Abap"), ("APL", "Apl"), ("Arduino C++", "Arduino"),
    ("Ark TypeScript", "ArkTS"), ("ASN.1", "Asn1"), ("ASP", "Asp"),
    ("ASP.NET", "AspNet"), ("GNU Style Assembly", "AssemblyGAS"), ("ATS", "Ats"),
    ("AXAML", "AvaloniaXaml"), ("BASH", "Bash"), ("BQN", "Bqn"),
    ("C Header", "CHeader"), ("C#", "CSharp"), ("C Shell", "CShell"),
    ("CIL (SELinux)", "Cil"), ("COBOL", "Cobol"), ("ColdFusion CFScript", "ColdFusionScript"),
    ("C++", "Cpp"), ("C++ Header", "CppHeader"), ("C++ Module", "CppModule"),
    ("CSS", "Css"), ("CUDA", "Cuda"), ("CUE", "Cue"),
    ("DAML", "Daml"), ("Device Tree", "DeviceTree"), (".NET Resource", "DotNetResource"),
    ("Dream Maker", "DreamMaker"), ("Dust.js", "Dust"), ("EdgeDB Schema Definition", "ESDL"),
    ("8th", "Eighth"), ("Emacs Lisp", "Elisp"), ("Emacs Dev Env", "EmacsDevEnv"),
    ("F#", "FSharp"), ("FlatBuffers Schema", "FlatBuffers"), ("Forge Config", "ForgeConfig"),
    ("FORTRAN Legacy", "FortranLegacy"), ("FORTRAN Modern", "FortranModern"), ("F*", "Fstar"),
    ("GDB Script", "GDB"), ("GDScript", "GdScript"), ("GDShader", "GdShader"),
    ("Gherkin (Cucumber)", "Gherkin"), ("Glimmer JS", "GlimmerJs"), ("Glimmer TS", "GlimmerTs"),
    ("GLSL", "Glsl"), ("Go HTML", "Gohtml"), ("GraphQL", "Graphql"),
    ("HCL", "Hcl"), ("HEX", "Hex"), ("HICAD", "HiCad"),
    ("hledger", "Hledger"), ("HLSL", "Hlsl"), ("HTML", "Html"),
    ("INI", "Ini"), ("Intel HEX", "IntelHex"), ("JAI", "Jai"),
    ("jq", "Jq"), ("JSON", "Json"), ("JSX", "Jsx"),
    ("Jupyter Notebooks", "Jupyter"), ("Kakoune script", "KakouneScript"), ("Korn shell", "Ksh"),
    ("KV Language", "KvLanguage"), ("LALRPOP", "Lalrpop"), ("LESS", "Less"),
    ("Lingua Franca", "LinguaFranca"), ("LD Script", "LinkerScript"), ("Common Lisp", "Lisp"),
    ("LOLCODE", "LolCode"), ("M1 Assembly", "M1Assembly"), ("MDX", "Mdx"),
    ("Metal Shading Language", "Metal"), ("Module-Definition", "ModuleDef"), ("Monkey C", "MonkeyC"),
    ("MSBuild", "MsBuild"), ("Not Quite Perl", "NotQuitePerl"), ("NuGet Config", "NuGetConfig"),
    ("Objective-C", "ObjectiveC"), ("Objective-C++", "ObjectiveCpp"), ("Open Policy Agent", "OpenPolicyAgent"),
    ("OpenQASM", "OpenQasm"), ("OpenSCAD", "OpenScad"), ("OpenType Feature File", "OpenType"),
    ("Lauterbach PRACTICE Script", "PRACTICE"), ("PSL Assertion", "PSL"), ("Pacman's makepkg", "PacmanMakepkg"),
    ("PHP", "Php"), ("PlantUML", "PlantUml"), ("PO File", "Po"),
    ("PostCSS", "PostCss"), ("Protocol Buffers", "Protobuf"), ("QCL", "Qcl"),
    ("QML", "Qml"), ("Rusty Object Notation", "RON"), ("RPM Specfile", "RPMSpecfile"),
    ("Ren'Py", "Renpy"), ("Ruby HTML", "RubyHtml"), ("SRecode Template", "SRecode"),
    ("Shell", "Sh"), ("Standard ML (SML)", "Sml"), ("Specman e", "SpecmanE"),
    ("Spice Netlist", "Spice"), ("SQF", "Sqf"), ("SQL", "Sql"),
    ("Stratego/XT", "Stratego"), ("SVG", "Svg"), ("SWIG", "Swig"),
    ("TCL", "Tcl"), ("TeX", "Tex"), ("Plain Text", "Text"),
    ("TOML", "Toml"), ("TSX", "Tsx"), ("TTCN-3", "Ttcn"),
    ("Unreal Markdown", "UnrealDeveloperMarkdown"), ("Unreal Plugin", "UnrealPlugin"), ("Unreal Project", "UnrealProject"),
    ("Unreal Script", "UnrealScript"), ("Unreal Shader", "UnrealShader"), ("Unreal Shader Header", "UnrealShaderHeader"),
    ("Ur/Web", "UrWeb"), ("Ur/Web Project", "UrWebProject"), ("VB6/VBA", "VB6"),
    ("Apache Velocity", "Velocity"), ("Verilog Args File", "VerilogArgsFile"), ("VHDL", "Vhdl"),
    ("Vim Script", "VimScript"), ("Visual Basic", "VisualBasic"), ("Visual Studio Project", "VisualStudioProject"),
    ("Visual Studio Solution", "VisualStudioSolution"), ("WebGPU Shader Language", "WGSL"), ("The WenYan Programming Language", "WenYan"),
    ("XAML", "Xaml"), ("Xcode Config", "XcodeConfig"), ("XML", "Xml"),
    ("YAML", "Yaml"), ("ZoKrates", "Zokrates")]

private def enumName (lang : String) : String :=
  (langEnums.lookup lang).getD lang

private def formatDoc (style : String) : Doc :=
  let sep := match style with | "commas" => "," | "underscores" => "_" | "dots" => "." | _ => ""
  let q (s : String) := atom (debugQuote false s)
  record "CustomFormat" [
    ("dec", newtype "DecString" (q ".")), ("grp", atom "Standard"),
    ("inf", newtype "InfString" (q "∞")), ("min", newtype "MinString" (q "-")),
    ("nan", newtype "NanString" (q "NaN")), ("plus", newtype "PlusString" (q "+")),
    ("sep", newtype "SepString" (q sep)) ]

/-- CLI debug record as logged, excluding the leading timestamp and final newline.
    The reference selects DEBUG at level 2 and TRACE at level 3 (not at 4+). -/
def config (args : List String) (o : Options) : String :=
  if o.verbose != 2 && o.verbose != 3 then "" else
  let ms := getMatches args
  let getRow (k : String) := ms.find? (fun r => r.key == k)
  let val (k : String) := (getRow k).bind fun r => r.groups.head?.bind List.head?
  let flag (k : String) := atom ((val k).getD "false")
  let enumVal (k : String) := optDoc ((val k).map fun s => atom s.toLower.capitalize)
  let columns := optDoc <| (val "columns").map (fun _ => atom (toString o.columns))
  let ty := (getRow "types").map (fun r =>
    let names := r.groups.reverse.flatMap (fun g => g.reverse.flatMap (fun s => s.splitOn ","))
    let langs := names.filterMap (fun s =>
      if s.trimAscii.toString != s then none else Tokei.Catalog.byName s)
    arr (langs.map (fun l => atom (enumName l))))
  let argsMap := record "FlatMap" [
    ("keys", arr (ms.map fun r => atom (debugQuote false r.key))),
    ("values", arr (ms.map matchedDoc))]
  let rev := (getRow "rsort").isSome
  let cli := record "Cli" [
    ("matches", record "ArgMatches" [("args", argsMap), ("subcommand", atom "None")]),
    ("columns", columns), ("files", flag "files"), ("hidden", flag "hidden"),
    ("no_ignore", flag "no_ignore"), ("no_ignore_parent", flag "no_ignore_parent"),
    ("no_ignore_dot", flag "no_ignore_dot"), ("no_ignore_vcs", flag "no_ignore_vcs"),
    ("output", enumVal "output"), ("streaming", enumVal "streaming"),
    ("print_languages", flag "languages"), ("sort", enumVal (if rev then "rsort" else "sort")),
    ("sort_reverse", atom (toString rev)), ("types", optDoc ty),
    ("compact", flag "compact"), ("number_format", formatDoc ((val "num_format_style").getD "plain")) ]
  "DEBUG tokei::cli] CLI Config: " ++ cli 1

-- The trace distinguishes the fast single-line classifier, its initial parallel
-- chunk, and the stateful quote/comment scanner. Counters in the scanner do
-- not start at the totals returned by the fast chunk.
private inductive Form
  | quote | verbatim | doc | comment | nested | special
  deriving BEq

private structure Delim where
  first : String
  last : String
  kind : Form

private structure Grammar where
  delims : List Delim := []
  lineComments : List String := []
  literate : Bool := false

private def quo (s : String) : Delim := ⟨s,s,.quote⟩
private def traceGrammars : List (List String × Grammar) :=
  [
    (["C", "C Header", "Objective-C", "Java", "Go", "Scala", "Groovy", "GLSL", "ReScript", "Objective-C++"], ⟨[⟨"/*", "*/", .comment⟩, quo "\""], ["//"], false⟩),
    (["C++", "C++ Header", "Arduino C++", "C++ Module"], ⟨[⟨"R\"(", ")\"", .verbatim⟩, ⟨"/*", "*/", .comment⟩, quo "\""], ["//"], false⟩),
    (["C#"], ⟨[⟨"@\"", "\"", .verbatim⟩, ⟨"/*", "*/", .comment⟩, quo "\""], ["//"], false⟩),
    (["JavaScript", "TypeScript", "JSX", "TSX", "Ark TypeScript"], ⟨[⟨"/*", "*/", .comment⟩, quo "\"", quo "'", quo "`"], ["//"], false⟩),
    (["Kotlin"], ⟨[quo "\"\"\"", ⟨"/*", "*/", .nested⟩, quo "\""], ["//"], false⟩),
    (["Swift"], ⟨[⟨"/*", "*/", .nested⟩, quo "\""], ["//"], false⟩),
    (["Dart"], ⟨[quo "\"\"\"", quo "'''", ⟨"/*", "*/", .comment⟩, quo "\"", quo "'"], ["//"], false⟩),
    (["PHP"], ⟨[⟨"/*", "*/", .comment⟩, quo "\"", quo "'"], ["//", "#"], false⟩),
    (["JSON"], ⟨[], [], false⟩),
    (["XML", "SVG"], ⟨[⟨"<!--", "-->", .comment⟩, quo "\"", quo "'"], [], false⟩),
    (["HTML", "Svelte"], ⟨[⟨"<script", "</script>", .special⟩, ⟨"<style", "</style>", .special⟩, ⟨"<!--", "-->", .comment⟩, quo "\"", quo "'"], [], false⟩),
    (["CSS", "LESS", "Sass", "PostCSS"], ⟨[⟨"/*", "*/", .comment⟩, quo "\"", quo "'"], ["//"], false⟩),
    (["Rust"], ⟨[⟨"r##\"", "\"##", .verbatim⟩, ⟨"///", "", .special⟩, ⟨"//!", "", .special⟩, ⟨"r#\"", "\"#", .verbatim⟩, ⟨"#\"", "\"#", .quote⟩, ⟨"/*", "*/", .nested⟩, quo "\""], ["//"], false⟩),
    (["Python", "Cython"], ⟨[⟨"\"\"\"", "\"\"\"", .doc⟩, ⟨"'''", "'''", .doc⟩, quo "\"", quo "'"], ["#"], false⟩),
    (["BASH", "Shell", "Zsh", "Fish", "YAML", "Dockerfile", "Perl", "Nushell", "Korn shell"], ⟨[quo "\"", quo "'"], ["#"], false⟩),
    (["PowerShell"], ⟨[⟨"<#", "#>", .comment⟩, quo "\"", quo "'"], ["#"], false⟩),
    (["CMake"], ⟨[quo "\""], ["#"], false⟩),
    (["Makefile", "R"], ⟨[], ["#"], false⟩),
    (["TOML", "Elixir", "Cargo Lock"], ⟨[quo "\"\"\"", quo "'''", quo "\"", quo "'"], ["#"], false⟩),
    (["INI"], ⟨[], ["#", ";"], false⟩),
    (["SQL"], ⟨[⟨"/*", "*/", .comment⟩, quo "'"], ["--"], false⟩),
    (["Ruby"], ⟨[⟨"=begin", "=end", .comment⟩, quo "\"", quo "'"], ["#"], false⟩),
    (["Lua"], ⟨[⟨"--[[", "]]", .comment⟩, quo "\"", quo "'"], ["--"], false⟩),
    (["Haskell"], ⟨[⟨"{-", "-}", .nested⟩], ["--"], false⟩),
    (["Lean"], ⟨[⟨"/-", "-/", .nested⟩], ["--"], false⟩),
    (["OCaml"], ⟨[⟨"(*", "*)", .comment⟩, quo "\""], [], false⟩),
    (["F#"], ⟨[⟨"(*", "*)", .comment⟩, quo "\""], ["//"], false⟩),
    (["Erlang", "TeX"], ⟨[], ["%"], false⟩),
    (["Julia"], ⟨[quo "\"\"\"", ⟨"#=", "=#", .nested⟩, quo "\""], ["#"], false⟩),
    (["Nix"], ⟨[⟨"/*", "*/", .comment⟩, quo "\""], ["#"], false⟩),
    (["Zig"], ⟨[quo "\""], ["//"], false⟩),
    (["Protocol Buffers"], ⟨[], ["//"], false⟩),
    (["Assembly"], ⟨[quo "\"", quo "'"], [";"], false⟩),
    (["Visual Basic"], ⟨[quo "\""], ["'"], false⟩),
    (["Vim Script"], ⟨[quo "\"", quo "'"], ["\""], false⟩),
    (["Vue"], ⟨[⟨"<template", "</template>", .special⟩, ⟨"<script", "</script>", .special⟩, ⟨"<style", "</style>", .special⟩, ⟨"<!--", "-->", .comment⟩, ⟨"/*", "*/", .comment⟩, quo "\"", quo "'", quo "`"], ["//"], false⟩),
    (["Markdown"], ⟨[⟨"```", "", .special⟩], [], true⟩),
    (["Plain Text"], ⟨[], [], true⟩),
    (["HCL"], ⟨[⟨"/*", "*/", .comment⟩, quo "\""], ["//", "#"], false⟩),
    (["Clojure"], ⟨[quo "\""], [";"], false⟩),
    (["D"], ⟨[⟨"/+", "+/", .nested⟩, ⟨"/*", "*/", .comment⟩, quo "\"", quo "'"], ["//"], false⟩),
    (["Ada"], ⟨[], ["--"], false⟩),
    (["ABAP"], ⟨[], ["*", "\""], false⟩),
    (["Prolog"], ⟨[⟨"/*", "*/", .comment⟩, quo "\""], ["%"], false⟩),
    (["Pascal"], ⟨[⟨"(*", "*)", .nested⟩, ⟨"{", "}", .nested⟩, quo "'"], ["//"], false⟩),
    (["CoffeeScript"], ⟨[⟨"###", "###", .comment⟩, quo "\"", quo "'"], ["#"], false⟩),
    (["VHDL"], ⟨[⟨"/*", "*/", .comment⟩], ["--"], false⟩),
    (["Batch"], ⟨[], ["REM", "rem", "::"], false⟩)
  ]

private def grammarOf (lang : String) : Grammar :=
  ((traceGrammars.find? (fun g => g.1.contains lang)).map Prod.snd).getD {}

private def lMsg (s : String) := "TRACE tokei::language::language_type] " ++ s
private def sMsg (s : String) := "TRACE tokei::language::syntax] " ++ s

private def keepLines : List String → List String
  | [] => []
  | [s] => if s.isEmpty then [] else [s]
  | s :: t :: ts => (s ++ "\n") :: keepLines (t :: ts)

private def physicalLines (s : String) := keepLines (s.splitOn "\n")

private def isSpace (c : Char) : Bool :=
  c.toNat == 32 || (c.toNat >= 9 && c.toNat <= 13)

private def trimLine (s : String) : String :=
  String.ofList (((s.toList.dropWhile isSpace).reverse.dropWhile isSpace).reverse)

private def hardLine (g : Grammar) (s : String) : Bool :=
  g.delims.any (fun d => s.contains d.first)

private def isCommentDelim (doc : Bool) (d : Delim) : Bool :=
  d.kind == .comment || d.kind == .nested || (doc && d.kind == .doc)

private def tagStart (d : Delim) : String :=
  (match d.kind with
  | .nested => "Start nested "
  | .doc => "Start Doc "
  | .verbatim => "Start verbatim "
  | _ => "Start ") ++ debugQuote false d.first

private structure Scan where
  stack : List Delim := []
  logs : List String := [] -- reversed, syntax bodies
  embed : Option (Delim × Nat) := none

private def fits (s : String) (chars : List Char) := s.toList.isPrefixOf chars

-- Consume a physical line from left to right. A nonzero skip carries the
-- suffix length of a delimiter already consumed; recursion is structural.
private def scan (g : Grammar) (st : Scan) (pos skip : Nat) : List Char → Scan
  | [] => st
  | c :: cs =>
    let chars := c :: cs
    let next := pos + 1
    if skip != 0 then scan g st next (skip-1) cs else
    match st.stack with
    | d :: ds =>
      let plainQuote := d.kind == .quote || d.kind == .doc
      if plainQuote && c == '\\' then scan g st next 1 cs
      else if fits d.last chars then
        let msg := "End " ++ debugQuote false d.last ++ (if ds.isEmpty then "" else ". Still in comments.")
        scan g {st with stack := ds, logs := msg :: st.logs} next (d.last.length - 1) cs
      else if d.kind == .nested then
        match g.delims.find? (fun e => e.kind == .nested && fits e.first chars) with
        | some e => scan g {st with stack := e :: st.stack, logs := tagStart e :: st.logs} next (e.first.length-1) cs
        | none => scan g st next 0 cs
      else scan g st next 0 cs
    | [] =>
      if c == '\\' && (cs.head? == some '\\' || cs.head? == some '"' || cs.head? == some '\'') then
        scan g st next 1 cs
      else match g.delims.find? (fun d => fits d.first chars) with
        | some d =>
          if d.kind == .special then { st with embed := some (d,pos) }
          else scan g { st with stack := [d], logs := tagStart d :: st.logs } next (d.first.length-1) cs
        | none =>
          match g.lineComments.find? (fun v => fits v chars) with
          | some v => { st with logs := ("Start " ++ debugQuote false v) :: st.logs }
          | none => scan g st next 0 cs

private structure Walk where
  stack : List Delim := []
  counts : Counts := {}
  logs : List String := [] -- reversed, with module/level headers

private def addLogs (w : Walk) (ls : List String) : Walk :=
  { w with logs := ls.foldl (fun acc msg => msg :: acc) w.logs }

private def addLog (w : Walk) (s : String) : Walk := { w with logs := s :: w.logs }

private def recordSimple (w : Walk) (g : Grammar) (s : String) : Walk :=
  let n := w.counts
  if s.isEmpty then
    { w with counts := { n with blanks := n.blanks+1 }, logs := sMsg ("Blank No." ++ toString (n.blanks+1)) :: w.logs }
  else
    let ls := sMsg "^ Skippable" :: w.logs
    if g.literate || g.lineComments.any (fun t => s.startsWith t) then
      { w with counts := { n with comments := n.comments+1 }, logs := sMsg ("Comment No." ++ toString (n.comments+1)) :: ls }
    else
      { w with counts := { n with code := n.code+1 }, logs := sMsg ("Code No." ++ toString (n.code+1)) :: ls }

private def recordScanned (w : Walk) (g : Grammar) (doc : Bool) (outStack : List Delim) (s : String) : Walk :=
  let n := w.counts
  let oldCom := w.stack.any (isCommentDelim doc)
  let startsCom := g.delims.any (fun d => isCommentDelim doc d && s.startsWith d.first)
  let endsCom := g.delims.any (fun d => isCommentDelim doc d && s.endsWith d.last)
  let com := g.literate || oldCom ||
    (w.stack.isEmpty &&
      (g.lineComments.any (fun l => s.startsWith l) || startsCom && (endsCom || outStack.any (isCommentDelim doc))))
  let ls := lMsg s :: w.logs
  if com then
    let m := n.comments+1
    let ls := lMsg ("Comment No." ++ toString m) :: ls
    { w with
      stack := outStack
      counts := { n with comments := m }
      logs := lMsg ("Was the Comment stack empty?: " ++ toString (!oldCom)) :: ls }
  else
    { w with stack := outStack, counts := {n with code := n.code+1}, logs := lMsg ("Code No." ++ toString (n.code+1)) :: ls }

private def countSimpleComments (g : Grammar) (rows : List String) : Nat :=
  rows.foldl (fun n raw =>
    let s := trimLine raw
    if !s.isEmpty && (g.literate || g.lineComments.any (fun x => s.startsWith x)) then n+1 else n) 0

private abbrev TraceChild := String → String → List String

private def ended (d : Delim) (cs : List Char) := (String.ofList (cs.drop d.first.length))

private def pushScanLogs (w : Walk) (sc : Scan) : Walk :=
  addLogs w (sc.logs.reverse.map sMsg)

private def pushFallback (w : Walk) (g : Grammar) (doc : Bool) (row : String) : Walk :=
  let plain := { g with delims := g.delims.filter (fun e => e.kind != .special) }
  let sc := scan plain { stack := w.stack } 0 0 row.toList
  recordScanned (pushScanLogs w sc) g doc sc.stack (trimLine row)

private def takeDoc (child : TraceChild) (w : Walk) (d : Delim) (pos : Nat) (row : String)
    (rest : List String) : Walk × List String := Id.run do
  -- Blank separators between two doc lines of the same kind are logged, but
  -- omitted from the Markdown child. Trailing blank lines belong to the parent.
  let rs := rest.takeWhile fun s =>
    let s := trimLine s
    s.isEmpty || s.startsWith d.first
  let more := (rs.reverse.dropWhile (fun s => (trimLine s).isEmpty)).reverse
  let before := (row.toList.take pos).reverse.takeWhile isSpace
  let first := String.ofList (before.reverse ++ row.toList.drop pos)
  let docs := first :: more
  let w := addLogs w (docs.map (fun s => sMsg (s.replace "\n" "\n    ")))
  let md := String.join <| docs.map fun s =>
    let chars := s.toList.dropWhile isSpace
    if fits d.first chars then ended d chars else ""
  let w := addLog w (sMsg ("Markdown found: " ++ debugQuote false md))
  return (addLogs w (child "Markdown" (trimLine md)), rest.drop more.length)

-- Split the remaining stream at the next close delimiter, keeping a possible
-- same-line parent suffix. Only lines through the close are materialized.
private def toClose (needle : String) (acc : List String) :
    List String → String × Option (String × List String)
  | [] => (String.join acc.reverse, none)
  | x :: xs =>
    if !x.contains needle then toClose needle (x::acc) xs
    else match x.splitOn needle with
      | a::bs => (String.join (a::acc).reverse, some (String.intercalate needle bs, xs))
      | [] => toClose needle (x::acc) xs

private def withFirstLine (s : String) (rest : List String) :=
  if s.isEmpty then rest else s :: rest

private def takeFence (child : TraceChild) (w : Walk) (g : Grammar) (doc : Bool)
    (d : Delim) (pos : Nat) (row : String) (rest : List String) : Walk × List String := Id.run do
  let cs := row.toList.drop (pos + d.first.length)
  let info := cs.takeWhile (fun c => !isSpace c)
  let tailPart := cs.drop info.length
  if info.isEmpty || tailPart.isEmpty then
    return (pushFallback w g doc row, rest)
  let (body, close) := toClose d.first [] (withFirstLine (String.ofList (tailPart.drop 1)) rest)
  let (w,next) := match close with
    | none => (w, [])
    | some (suffix, rows) =>
      let space := suffix.toList.take 1 |>.filter isSpace
      let log := debugQuote false (d.first ++ String.ofList space)
      (addLog w (sMsg log), withFirstLine ((suffix.drop space.length).toString) rows)
  let tags := (String.ofList info).splitOn ","
  match tags.findSome? Tokei.Catalog.byName with
  | none => return (pushFallback w g doc row, rest)
  | some lang =>
    let w := addLog w (sMsg (lang ++ " BLOCK: " ++ debugQuote false body))
    let w := addLogs w (child lang (trimLine body))
    return ({w with counts := {w.counts with comments := w.counts.comments+2}}, next)

private def tagLang (d : Delim) (tag : String) : String :=
  if d.first == "<template" then "HTML" else if d.first == "<style" then "CSS"
  else if tag.contains "application/json" then "JSON"
  else if tag.contains "typescript" then "TypeScript" else "JavaScript"

private def takeTag (child : TraceChild) (w : Walk) (g : Grammar) (doc : Bool)
    (d : Delim) (pos : Nat) (row : String) (rest : List String) : Walk × List String := Id.run do
  let atTag := row.toList.drop pos
  let tag := atTag.takeWhile (· != '>')
  if tag.length >= atTag.length then return (pushFallback w g doc row, rest)
  let after := String.ofList (atTag.drop (tag.length+1))
  let (body, endTag) := toClose d.last [] (withFirstLine after rest)
  let some (suffix, rows) := endTag | return (pushFallback w g doc row, rest)
  if (trimLine body).isEmpty then return (pushFallback w g doc row, rest)
  let horiz (c : Char) := c == ' ' || c == '\t'
  let b := ((body.toList.dropWhile horiz).reverse.dropWhile horiz).reverse
  let b := if b.length < 2 then b else b.drop 1
  let w := addLogs w (child (tagLang d (String.ofList tag)) (String.ofList b))
  return ({ w with counts := {w.counts with code := w.counts.code+1} }, (d.last ++ suffix) :: rows)

private def walkLines (g : Grammar) (doc : Bool) (child : TraceChild) :
    Nat → Walk → List String → Walk
  | 0, w, _ => w
  | _+1, w, [] => w
  | fuel+1, w, row :: rest =>
    let s := trimLine row
    let w := addLog w (lMsg s)
    let (w,rest) := Id.run do
      if w.stack.isEmpty && !hardLine g row then return (recordSimple w g s, rest)
      let hit := scan g { stack := w.stack } 0 0 row.toList
      match hit.embed with
      | none => return (recordScanned (pushScanLogs w hit) g doc hit.stack s, rest)
      | some (d,pos) =>
        if d.first == "///" || d.first == "//!" then
          return takeDoc child (pushScanLogs w hit) d pos row rest
        else if d.first == "```" then return takeFence child w g doc d pos row rest
        else return takeTag child w g doc d pos row rest
    walkLines g doc child fuel w rest

private def walkFile (g : Grammar) (doc : Bool) (child : TraceChild) (content : String) : Walk :=
  let lines := physicalLines content
  let before := lines.takeWhile (fun s => !hardLine g s)
  let after := lines.dropWhile (fun s => !hardLine g s)
  if before.isEmpty || after.isEmpty then walkLines g doc child (content.length+1) {} lines
  else
    let init : Walk := { logs := [lMsg ("Using Simple Parse on " ++ debugQuote false (String.join before))] }
    let w := walkLines g doc child (content.length+1) init after
    { w with counts := { w.counts with comments := w.counts.comments + countSimpleComments g before } }

-- Budget by input length rather than imposing a limit on nesting. Successful
-- descents omit at least the parent opener from the new child input.
private def descend (doc : Bool) : Nat → String → String → Walk
  | 0, _, _ => {}
  | n+1, lang, raw => walkFile (grammarOf lang) doc (fun l b => (descend doc n l b).logs.reverse) raw

private def traceRun (lang content : String) (doc : Bool) : Walk :=
  let raw := if content.startsWith "\uFEFF" then (content.drop 1).toString else content
  descend doc (raw.length+1) lang raw

/-- With a known configuration, use this variant to disambiguate doc strings. -/
def traceWithDocStrings (docStrings : Bool) (lang content : String) : List String :=
  (traceRun lang content docStrings).logs.reverse

/-- File-level TRACE entries. For Pythonic doc strings, use the reported
    comments count to distinguish the two lexer modes when they differ. -/
def trace (lang content : String) (stats : Stats) : List String :=
  let w := traceRun lang content false
  if (lang == "Python" || lang == "Cython") && w.counts.comments < stats.counts.comments then
    let withDocs := traceRun lang content true
    if withDocs.counts.comments == stats.counts.comments then withDocs.logs.reverse else w.logs.reverse
  else w.logs.reverse


-- Log helpers for the walker: the caller supplies the path, matching pattern
-- and (for ignore files) its origin; these routines perform no FS lookup.
private structure GlobView where
  original : String
  actual : String
  white : Bool
  onlyDir : Bool

private def globView (cli : Bool) (pattern : String) : Option GlobView := Id.run do
  let line := (if cli then "!" else "") ++ pattern
  let line := if line.endsWith "\\ " then line else String.ofList ((line.toList.reverse.dropWhile isSpace).reverse)
  if line.isEmpty || line.startsWith "#" then return none
  let white := line.startsWith "!"
  let escaped := line.startsWith "\\!" || line.startsWith "\\#"
  let pat := (line.drop (if white || escaped then 1 else 0)).toString
  let anchored := pat.startsWith "/"
  let dir := pat.endsWith "/"
  let path := (pat.drop (if anchored then 1 else 0)).toString
  let path := if dir then (path.dropEnd 1).toString else path
  let actual := if !anchored && !path.contains "/" && path != "**" then "**/" ++ path else path
  let actual := if actual.endsWith "/**" then actual ++ "/*" else actual
  return some ⟨line, actual, white, dir⟩

/-- Hidden-file walker debug line (without timestamp/final LF). -/
def ignoredHidden (path : String) : String :=
  "DEBUG ignore::walk] ignoring " ++ path ++ ": Ignore(IgnoreMatch(Hidden))"

/-- Format a matched ignore decision. Omit fromFile for a CLI --exclude,
    otherwise pass the ignore file name in walker form (e.g. "./.ignore"). -/
def ignoredGlob (path pattern : String) (fromFile : Option String := none) : String := Id.run do
  let some gv := globView fromFile.isNone pattern | return ""
  let source := fromFile.elim "None" (fun p => "Some(" ++ debugQuote true p ++ ")")
  let glob := "Glob { from: " ++ source ++ ", original: " ++ debugQuote false gv.original ++
    ", actual: " ++ debugQuote false gv.actual ++ ", is_whitelist: " ++ toString gv.white ++
    ", is_only_dir: " ++ toString gv.onlyDir ++ " }"
  let pos := fromFile.isSome && gv.white
  let pat := if fromFile.isNone then "Override(Glob(Matched(" ++ glob ++ ")))" else "Gitignore(" ++ glob ++ ")"
  return "DEBUG ignore::walk] " ++ (if pos then "whitelisting " else "ignoring ") ++ path ++
    (if pos then ": Whitelist" else ": Ignore") ++ "(IgnoreMatch(" ++ pat ++ "))"

private structure Frag where
  tok : String
  regex : String
  literal : Option Char := none

private def charFmt (c : Char) : String :=
  let s := String.singleton c
  let inside := if c == '"' then s else ((debugQuote true s).drop 1 |>.dropEnd 1).toString
  "'" ++ inside ++ "'"

private def reChar (c : Char) : String :=
  if c.toNat >= 128 || c.toNat < 32 then
    String.join ((String.singleton c).toUTF8.data.toList.map fun u =>
      "\\x" ++ String.ofList [hexDigit (u.toNat/16),hexDigit (u.toNat%16)])
  else if "\\.+()|[]{}?*^$#&-~".toList.contains c then "\\" ++ String.singleton c else String.singleton c

private def literalFrag (c : Char) : Frag := ⟨"Literal(" ++ charFmt c ++ ")", reChar c, some c⟩
private def tokList (fs : List Frag) := "Tokens([" ++ String.intercalate ", " (fs.map Frag.tok) ++ "])"
private def fragReg (fs : List Frag) := String.join (fs.map Frag.regex)

private def ranges : List Char → List (Char × Char)
  | a::'-'::b::rest => (a,b) :: ranges rest
  | a::rest => (a,a) :: ranges rest
  | [] => []

private def classFrag (inside : List Char) : Except String Frag := do
  let neg := inside.head? == some '!' || inside.head? == some '^'
  let rs := ranges (if neg then inside.drop 1 else inside)
  if let some (a,b) := rs.find? (fun (a,b) => a>b) then throw ("invalid range; " ++ charFmt a ++ " > " ++ charFmt b)
  let toks := String.intercalate ", " (rs.map fun (a,b) => "(" ++ charFmt a ++ ", " ++ charFmt b ++ ")")
  let reg := String.join (rs.map fun (a,b) => if a==b then reChar a else reChar a ++ "-" ++ reChar b)
  return ⟨"Class { negated: " ++ toString neg ++ ", ranges: [" ++ toks ++ "] }",
    (if neg then "[^" else "[") ++ reg ++ "]", none⟩

private def globTokens : Nat → Bool → List Char → Except String (List Frag)
  | 0, _, _ => .ok []
  | _+1, _, [] => .ok []
  | n+1, first, c::cs => do
    let chars := c::cs
    let go := globTokens n false
    if first && (fits "**/" chars || chars == ['*','*']) then
      return ⟨"RecursivePrefix","(?:/?|.*/)",none⟩ :: (← go (chars.drop 3))
    if fits "/**/" chars then
      if fits "/**/" (chars.drop 3) then return ← go (chars.drop 3)
      return ⟨"RecursiveZeroOrMore","(?:/|/.*/)",none⟩ :: (← go (chars.drop 4))
    match c with
    | '\\' =>
      match cs with
      | [] => throw "dangling '\\'"
      | a::rs => return literalFrag a :: (← go rs)
    | '*' => return ⟨"ZeroOrMore","[^/]*",none⟩ :: (← go cs)
    | '?' => return ⟨"Any","[^/]",none⟩ :: (← go cs)
    | '[' =>
      let inside := cs.takeWhile (· != ']')
      if inside.length == cs.length then throw "unclosed character class; missing ']'"
      return (← classFrag inside) :: (← go (cs.drop (inside.length+1)))
    | '{' =>
      let inside := cs.takeWhile (· != '}')
      if inside.contains '{' then throw "nested alternate groups are not allowed"
      if inside.length == cs.length then throw "unclosed alternate group; missing '}' (maybe escape '{' with '[{]'?)"
      let arms := ((String.ofList inside).splitOn ",").reverse
      let gs ← arms.mapM (fun s => globTokens n false s.toList)
      let toks := "Alternates([" ++ String.intercalate ", " (gs.map tokList) ++ "])"
      let rs := (gs.map fragReg).filter (!·.isEmpty)
      let re := if rs.isEmpty then "" else "(?:" ++ String.intercalate "|" rs ++ ")"
      return ⟨toks,re,none⟩ :: (← go (cs.drop (inside.length+1)))
    | '}' => return ⟨"Alternates([])","",none⟩ :: (← go cs)
    | _ => return literalFrag c :: (← go cs)

private structure GlobSets where
  lits : List String := []
  bases : List String := []
  exts : List String := []
  required : List String := []
  suffixes : Nat := 0
  regexes : List String := []
  errors : List String := []
  valid : Nat := 0

private def addSet (s : String) (ss : List String) := if ss.contains s then ss else s :: ss

private def globClassify (st : GlobSets) (g : GlobView) (fs : List Frag) : GlobSets := Id.run do
  let isRec := fs.head?.any (fun f => f.tok == "RecursivePrefix")
  let rest := if isRec then fs.drop 1 else fs
  if !rest.isEmpty && rest.all (fun f => f.literal.isSome) then
    let lit := String.ofList (rest.filterMap Frag.literal)
    if isRec && !lit.contains "/" then return { st with bases := addSet lit st.bases }
    return { st with lits := addSet lit st.lits, suffixes := st.suffixes + (if isRec then 1 else 0) }
  let tailLits := (rest.reverse.takeWhile fun f => f.literal.isSome && f.literal != some '/').filterMap Frag.literal
  if tailLits.contains '.' then
    let ext := String.ofList ((tailLits.takeWhile (· != '.')).reverse)
    if isRec && rest.head?.any (fun f => f.tok == "ZeroOrMore") && rest.length == ext.length+2 then
      return {st with exts := addSet ext st.exts}
    return {st with required := addSet ext st.required}
  let re := "(?-u)^" ++ (if isRec && rest.isEmpty then ".*" else fragReg fs) ++ "$"
  let m := "DEBUG globset] glob converted to regex: Glob { glob: " ++ debugQuote false g.actual ++
    ", re: " ++ debugQuote false re ++ ", opts: GlobOptions { case_insensitive: false, literal_separator: true, backslash_escape: true, empty_alternates: false }, tokens: " ++ tokList fs ++ " }"
  return { st with regexes := m :: st.regexes }

/-- Globset builder diagnostics. Pass CLI exclude patterns as given, or set
    overrides to false to format a single ignore file's patterns. -/
def globset (patterns : List String) (overrides := true) : List String := Id.run do
  let gs := patterns.filterMap (globView overrides)
  let st := gs.foldl (init := ({} : GlobSets)) fun st g =>
    match globTokens (g.actual.length+1) true g.actual.toList with
    | .error msg =>
      if overrides then { st with errors := ("ERROR tokei::utils::fs] error parsing glob '" ++ g.original ++ "': " ++ msg) :: st.errors }
      else st
    | .ok fs => globClassify { st with valid := st.valid+1 } g fs
  if st.valid == 0 then return st.errors.reverse
  let msg := "DEBUG globset] built glob set; " ++ toString st.lits.length ++ " literals, " ++
    toString st.bases.length ++ " basenames, " ++ toString st.exts.length ++ " extensions, 0 prefixes, " ++
    toString st.suffixes ++ " suffixes, " ++ toString st.required.length ++ " required extensions, " ++
    toString st.regexes.length ++ " regexes"
  return st.errors.reverse ++ st.regexes.reverse ++ [msg]

def listConfig (args : List String) : String :=
  let rows := getMatches args
  let num (key : String) := ((rows.find? (·.key == key)).bind fun r =>
    r.groups.head?.bind fun g => g.head?.bind String.toNat?).getD 0
  config args { verbose := num "verbose", columns := num "columns" }

end Tokei.Logging
