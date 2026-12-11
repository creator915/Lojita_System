import Q.Core
import Q.Value
import Q.Numbers
import Q.Scope
import Q.Engine
import Q.Lex
import Q.Async
namespace Q.Repl
open Q.Core Q.Value Q.Scope Q.Engine

def paint (color s : String) := if s.isEmpty then "" else "\x1b[" ++ color ++ "m" ++ s ++ "\x1b[0m"

def highlight (s : String) : String := Id.run do
  let cs := s.toList
  let ts := Q.Lex.lex s
  let mut out := ""
  let mut atPos := 0
  for i in [:ts.size] do
    let t := ts[i]?.getD default
    if t.k == "op" then continue
    let p := t.l.pos
    out := out ++ paint "32;1" (String.ofList ((cs.drop atPos).take (p-atPos)))
    if t.k == "eof" then break
    let nx := ts[i+1]?.getD default
    let mut col := "32;1"
    atPos := p+t.s.length
    if t.k == "num" then col := "32"
    else if ["str","bad","tail","tpl"].contains t.k then
      col := "36;1"
      atPos := if t.k == "bad" then cs.length else p+t.s.length+2
    else if ["let","const","var","return","if","else","function","for","class","typeof","new","switch"].contains t.s then col := "37;1"
    else if nx.s == "(" then col := "33;1"
    out := out ++ paint col (String.ofList ((cs.drop p).take (atPos-p)))
  return out

def back (n : Nat) :=
  if n == 0 then "" else "\x1b[" ++ (if n == 1 then "" else toString n) ++ "D"

def help (hex : Bool) :=
  "\\h          this help\n\\x         " ++ (if hex then "*" else " ") ++ "hexadecimal number display\n\\d         " ++
  (if hex then " " else "*") ++ "decimal number display\n\\t          toggle timing display\n\\clear      clear the terminal\n\\q          exit\n"

def evaluate (line : String) (hex : Bool) : M Unit := do
  try
    let val ← runSource engine.ev "<evalScript>" line
    Q.Async.drain engine.call
    put (.ref 1) "_" val
    let result ← inspect val true
    let mut r := result
    if hex then
      if let .num n := val then r := "0x" ++ Q.Numbers.radix (truncInt n) 16
    emit (paint "37;1" (r ++ "\n"))
  catch
    | .exc v st =>
      setStack v st
      emit (paint "31;1" ((← inspect v true) ++ "\n"))
    | e => throw e

def run : M Unit := do
  emit "QuickJS - Type \"\\h\" for help\nqjs > "
  let mut line := ""
  let mut hex := false
  for _ in [:10000] do
    let out := (← get).output
    let r ← perform (.prompt out.out)
    modify fun s => {s with output := {out with out := ""}}
    if r.bytes.isEmpty then return
    let strIn := (String.fromUTF8? r.bytes.toByteArray).getD ""
    for c in strIn.toList do
      if c == '\x04' then emit "\n"; return
      if c == '\n' || c == '\r' then
        emit "\n"
        let s := line.trimAscii.toString
        line := ""
        if s == "\\q" then return
        else if s == "\\h" || s == "\\?" then emit (help hex)
        else if s == "\\x" then hex := true
        else if s == "\\d" then hex := false
        else if s == "\\clear" then emit "\x1b[H\x1b[J"
        else if s.startsWith "\\" then emit ("Unknown directive: " ++ (s.drop 1).toString ++ "\n")
        else if !s.isEmpty then evaluate s hex
        emit "qjs > "
      else
        let n := line.length
        line := if c == '\x7f' || c == '\x08' then (line.dropEnd 1).toString else line.push c
        emit (back n ++ highlight line ++ "\x1b[J")

end Q.Repl
