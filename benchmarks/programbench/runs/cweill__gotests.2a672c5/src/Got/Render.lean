import Std
import Got.Types
import Got.Lex
import Got.Parser
import Got.Model
namespace Got.Render
open Got.Types Got.Lex Got.Parser Got.Model

abbrev Lines := List String
def indent (ls : Lines) := ls.map (fun s => "\t" ++ s.replace "\n" "\n\t")
def block (what : String) (ls : Lines) (ending : String := "}") :=
  [what ++ " {"] ++ indent ls ++ [ending]

def rows (rows : List (String × String)) : Lines := Id.run do
  let mut acc := []
  let mut groupRows := []
  for (name,ty) in rows do
    if ty.contains "\n" then
      acc := acc ++ align (groupRows ++ [(name,ty)])
      groupRows := []
    else groupRows := groupRows ++ [(name,ty)]
  return acc ++ align groupRows

def define (name : String) (ps : List Param) :=
  if ps.isEmpty then [] else
    block ("type " ++ name ++ " struct") (rows (ps.map fun p => (p.name,p.ty)))

def table (cfg : Config) (p : TestPlan) (cases : Lines) : Lines := Id.run do
  let mut attrs := if cfg.named then [] else [("name","string")]
  if !p.fields.isEmpty then attrs := attrs ++ [("fields","fields")]
  else if p.fn.recv.isSome then attrs := attrs ++ [(p.recv.name,p.recv.ty)]
  if !p.args.isEmpty then attrs := attrs ++ [("args","args")]
  attrs := attrs ++ p.outputs.map (fun o => ("want" ++ o.label, o.ty))
  if p.hasError then
    attrs := attrs ++ (if cfg.tmpl == "testify" then [("assertion","assert.ErrorAssertionFunc")] else [("wantErr","bool")])
  let typ := if cfg.named then "map[string]" else "[]"
  return define "fields" p.fields ++ define "args" p.args ++
    block ("tests := " ++ typ ++ "struct") (rows attrs) "}{" ++ indent cases ++ ["}"]

def prepare (p : TestPlan) : Lines := Id.run do
  let mut ls := []
  if p.makeRecv then
    let ty := p.recv.ty
    let decl := p.recv.name ++ " := " ++ (if ty.startsWith "*" then "&" else "") ++ unptr ty ++ "{"
    if p.fields.isEmpty then ls := [decl ++ "}"]
    else
      let values := align (p.fields.map (fun a => (a.name ++ ":", "tt.fields." ++ a.name ++ ",")))
      ls := [decl] ++ indent values ++ ["}"]
  return ls ++ p.buffers.map (· ++ " := &bytes.Buffer{}")

def nameRef (cfg : Config) := if cfg.named then "name" else "tt.name"
def msgFormat (cfg : Config) (p : TestPlan) : String :=
  let who := if p.fn.recv.isSome then unptr (recvType p.fn) ++ "." else ""
  let placeholders := if cfg.inputs then String.intercalate ", " (p.inputs.map fun _ => "%v") else ""
  (if cfg.nosub then "%q. " else "") ++ who ++ p.fn.name ++ "(" ++ placeholders ++ ")"

def fmtArgs (cfg : Config) (p : TestPlan) :=
  (if cfg.nosub then ", " ++ nameRef cfg else "") ++
    (if cfg.inputs then String.join (p.inputs.map (", " ++ ·)) else "")

def errorCheck (cfg : Config) (p : TestPlan) (inlineCall : Bool) : Lines :=
  let cont := !p.outputs.isEmpty
  let msg := (if cont && !cfg.nosub then "t.Fatalf" else "t.Errorf") ++
    "(\"" ++ msgFormat cfg p ++ " error = %v, wantErr %v\"" ++ fmtArgs cfg p ++ ", err, tt.wantErr)"
  let cond := "if " ++ (if inlineCall then "err := " ++ p.call ++ "; " else "") ++ "(err != nil) != tt.wantErr"
  block cond ([msg] ++ if cont && cfg.nosub then ["continue"] else []) ++
    if cont then block "if tt.wantErr" ["return"] else []

def checkOutput (cfg : Config) (p : TestPlan) (o : Output) (multi inlineCall : Bool) : Lines :=
  let got := "got" ++ o.label
  let want := "tt.want" ++ o.label
  let cmpArgs := "(" ++ want ++ ", " ++ got ++ ")"
  let diff := cfg.cmp && !o.simple
  let cond := if o.simple then got ++ " != " ++ want else
    if diff then "!cmp.Equal" ++ cmpArgs else "!reflect.DeepEqual(" ++ got ++ ", " ++ want ++ ")"
  let bindVal := if o.writer != "" then got ++ " := " ++ o.writer ++ ".String(); "
    else if inlineCall then got ++ " := " ++ p.call ++ "; " else ""
  let msg := msgFormat cfg p ++ (if multi then " " ++ got else "") ++
    " = %v, want %v" ++ (if diff then "\\ndiff=%s" else "")
  let values := fmtArgs cfg p ++ ", " ++ got ++ ", " ++ want ++ (if diff then ", cmp.Diff" ++ cmpArgs else "")
  block ("if " ++ bindVal ++ cond) ["t.Errorf(\"" ++ msg ++ "\"" ++ values ++ ")"]

def gotBind (p : TestPlan) (outs : List Output) :=
  let names := outs.map (fun o => "got" ++ o.label)
  String.intercalate ", " (names ++ if p.hasError then ["err"] else []) ++ " := " ++ p.call

def checks (cfg : Config) (p : TestPlan) : Lines := Id.run do
  let outs := p.outputs.filter (·.writer == "")
  let multi := outs.length > 1
  let inlineCall := !multi && !p.hasError
  let mut ls := []
  if multi || (p.hasError && !outs.isEmpty) then ls := [gotBind p outs]
  else if outs.isEmpty && !p.hasError then ls := [p.call]
  if p.hasError then ls := ls ++ errorCheck cfg p outs.isEmpty
  for o in p.outputs do ls := ls ++ checkOutput cfg p o multi inlineCall
  return ls

def assertions (cfg : Config) (p : TestPlan) : Lines := Id.run do
  let outs := p.outputs.filter (·.writer == "")
  let bindValues := outs.length > 1 || (p.hasError && !outs.isEmpty)
  let fmt := cfg.nosub || cfg.inputs
  let msg := "\"" ++ msgFormat cfg p ++ "\"" ++ fmtArgs cfg p
  let mut ls := if bindValues then [gotBind p outs] else []
  if p.hasError then
    let err := if bindValues then "err" else p.call
    ls := ls ++ ["tt.assertion(t, " ++ err ++ (if fmt then ", fmt.Sprintf(" ++ msg ++ ")" else "") ++ ")"]
  else if outs.isEmpty then ls := [p.call]
  for o in p.outputs do
    let exp := if o.writer != "" then o.writer ++ ".String()" else if bindValues then "got" ++ o.label else p.call
    let args := "t, tt.want" ++ o.label ++ ", " ++ exp
    ls := ls ++ [if fmt then "assert.Equalf(" ++ args ++ ", " ++ msg ++ ")" else "assert.Equal(" ++ args ++ ")"]
  return ls

def render (cfg : Config) (p : TestPlan) (cases : Lines := ["// TODO: Add test cases."]) : String :=
  let par := if cfg.par then ["t.Parallel()"] else []
  let body := prepare p ++ (if cfg.tmpl == "testify" then assertions cfg p else checks cfg p)
  let loopBody := if cfg.nosub then body else block ("t.Run(" ++ nameRef cfg ++ ", func(t *testing.T)") (par ++ body) "})"
  let noRefs := cfg.nosub && p.fn.recv.isNone && p.args.isEmpty && p.outputs.isEmpty
  let vars := if noRefs then "" else (if cfg.named then "name" else "_") ++ ", tt := "
  let loop := block ("for " ++ vars ++ "range tests") loopBody
  String.intercalate "\n" (block ("func " ++ testName p.fn ++ "(t *testing.T)") (par ++ table cfg p cases ++ loop))

end Got.Render
