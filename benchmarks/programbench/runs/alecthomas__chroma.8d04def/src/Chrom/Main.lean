import Chrom.Types
import Chrom.TokenLaws
import Chrom.Args
import Chrom.Registry
import Chrom.Style
import Chrom.UserLexer
import Chrom.Family
import Chrom.Prog
import Chrom.Template
import Chrom.Trace
import Chrom.Data
import Chrom.Scripts
import Chrom.Html
import Chrom.Render
import Chrom.Driver
namespace Chrom.Main
open Chrom.Types Chrom.Driver

def coreLang (lang : String) :=
  ["Go","Python","Python 2","C","C++","Objective-C","Java","Rust","JavaScript","TypeScript","C#","Kotlin","Scala","Swift","Dart","Zig","Julia","Haskell","Elixir","Groovy","R","fallback","plaintext"].contains lang

def nonData (lang s : String) : List Tok :=
  if coreLang lang then Chrom.Prog.lex lang s
  else (Chrom.Scripts.lex lang s).getD (Chrom.Family.lex lang s)

def embedded (lang s : String) : Option (List Tok) := (Chrom.Registry.named lang).map (fun l => nonData l s)

def lex (lang s : String) : List Tok :=
  if coreLang lang then Chrom.Prog.lex lang s
  else
    let bodyHtml := fun body => (Chrom.Data.lexWith embedded "HTML" body).getD [⟨"Text",body⟩]
    match Chrom.Template.lex bodyHtml lang s with
    | some ts => ts
    | none => (Chrom.Data.lexWith embedded lang s).getD (nonData lang s)

theorem token_stream_preservation (lang src : String) :
    Chrom.TokenLaws.characters (mergeTokens (lex lang src)) = Chrom.TokenLaws.characters (lex lang src) :=
  Chrom.TokenLaws.merge_preserves_input _

def checkTokens (file : String) (ts : List Tok) := Id.run do
  let mut reports := ""
  let mut ln := 1
  let mut col := 0
  for t in ts do
    if t.kind == "Error" then
      reports := reports ++ file ++ ":" ++ toString ln ++ ":" ++ toString col ++ " " ++ goQuote t.val ++ "\n"
    let cs := t.val.splitOn "\n"
    if cs.length <= 1 then col := col + t.val.length
    else
      ln := ln + cs.length-1
      col := (cs.getLast?.getD "").length
  return reports

def process (o : Opts) (css : String) (custom file : Option String) (s : String) : Output := Id.run do
  let chk := o.has "check" && file.isSome
  let work : String × List Tok := match custom with
    | none =>
      let found := if o.lexer == "autodetect" then (Chrom.Registry.byFile (file.getD o.filename)).orElse fun _ => Chrom.Registry.analyse s else Chrom.Registry.named o.lexer
      if found.isNone && o.has "fail" && !chk then ("_failed",[]) else
      let name := found.getD "fallback"
      (name,lex name s)
    | some xml =>
      match Chrom.UserLexer.lex o.lexer xml s with
      | .error msg => ("_error",[⟨"Error",msg⟩])
      | .ok ts => (o.lexer,ts)
  let (lang,ts) := work
  if lang == "_failed" then return (1,"","")
  if lang == "_error" then return codeErr ((ts.head?.map Tok.val).getD "invalid lexer")
  let tokens := mergeTokens ts
  let trace := if o.has "trace" then Chrom.Trace.render lang s ts else ""
  if chk then return (0,checkTokens (file.getD "") tokens,trace)
  let out := if o.formatter == "html" then Chrom.Html.render css o tokens else Chrom.Render.render css o tokens
  return (0,out,trace)

def app := run {
  parse := Chrom.Args.parseWithPaths
  help := Chrom.Args.helpAtColumns
  configure := Chrom.Style.configure
  customStyle := Chrom.Style.customCSS
  stylesheet := Chrom.Html.styles
  process }

end Chrom.Main
