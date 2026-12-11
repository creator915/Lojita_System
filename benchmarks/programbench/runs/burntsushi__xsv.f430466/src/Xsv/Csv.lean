import LojitaCtx.Posix.Types
import Xsv.Types
namespace Xsv.Csv
open LojitaCtx.Posix Xsv.Types

def special (v : String) (dflt : UInt8) : UInt8 :=
  if v == "\\t" then 9 else (b v).headD dflt

def tabFile (p : String) : Bool :=
  let n := ((p.splitOn "/").getLast?).getD ""
  (n.endsWith ".tsv" && n != ".tsv") || (n.endsWith ".tab" && n != ".tab")

structure Reader where
  delim : UInt8 := 44
  quote : Option UInt8 := some 34
  escape : Option UInt8 := none
  linePositions : Bool := false
  ignoreBefore : Nat := 0
  flexible : Bool := false
  deriving Inhabited

def settings (a : Args) (p : String) : Reader :=
  { delim := special (a.val "delimiter") (if tabFile p then 9 else 44)
    quote := if a.cmd == "input" then (if a.has "no-quoting" then none else some (special (a.val "quote") 34)) else some 34
    escape := if a.cmd == "input" && a.has "escape" then some (special (a.val "escape") 92) else none
    linePositions := a.cmd == "sample"
    ignoreBefore := if a.cmd == "slice" then a.num "index" (a.num "start") + (if a.noHead then 0 else 1) else 0
    flexible := a.cmd == "fixlengths" }

inductive Mode where
  | record | start | plain | quoted | afterQuote | escaped
  deriving Inhabited

structure Scan where
  mode : Mode := .record
  bytesRev : Bytes := []
  fieldsRev : Row := []
  rowsRev : Rows := []
  startsRev : List Nat := []
  linesRev : List Nat := []
  count : Nat := 0
  width : Nat := 0
  byte : Nat := 0
  line : Nat := 1
  startByte : Nat := 0
  startLine : Nat := 1
  error : String := ""

def closeRow (cfg : Reader) (s : Scan) : Scan :=
  let row := (s.bytesRev.reverse :: s.fieldsRev).reverse
  let w := row.length
  if !cfg.flexible && s.count != 0 && s.count >= cfg.ignoreBefore && w != s.width then
    {s with error := s!"CSV error: record {s.count} (line: {s.startLine}, byte: {s.startByte}): found record with {w} fields, but the previous record has {s.width} fields"}
  else
    {s with mode := .record, bytesRev := [], fieldsRev := [], rowsRev := row :: s.rowsRev,
            linesRev := if cfg.linePositions then s.startLine :: s.linesRev else [],
            startsRev := s.startByte :: s.startsRev, count := s.count+1, width := if s.count == 0 then w else s.width,
            startByte := s.byte, startLine := s.line}

def atom (cfg : Reader) (s : Scan) (x : UInt8) : Scan :=
  let nl := x == 10 || x == 13
  let s := {s with byte := s.byte+1, line := s.line + (if x == 10 then 1 else 0)}
  let plain := fun (s : Scan) =>
    if x == cfg.delim then {s with mode := .start, fieldsRev := s.bytesRev.reverse :: s.fieldsRev, bytesRev := []}
    else if nl then closeRow cfg s
    else {s with mode := .plain, bytesRev := x :: s.bytesRev}
  match s.mode with
  | .record => if nl then s else if some x == cfg.quote then {s with mode := .quoted} else plain s
  | .start => if some x == cfg.quote then {s with mode := .quoted} else plain s
  | .plain => plain s
  | .quoted =>
    if some x == cfg.quote then {s with mode := .afterQuote}
    else if some x == cfg.escape then {s with mode := .escaped}
    else {s with bytesRev := x :: s.bytesRev}
  | .afterQuote =>
    if some x == cfg.quote then {s with mode := .quoted, bytesRev := x :: s.bytesRev}
    else plain s
  | .escaped => {s with mode := .quoted, bytesRev := x :: s.bytesRev}

def scan (cfg : Reader) : Bytes → Scan → Scan
  | [], s => match s.mode with
    | .record => s
    | _ => closeRow cfg s
  | x :: xs, s =>
    let next := atom cfg s x
    if next.error.isEmpty then scan cfg xs next else next

def parse (cfg : Reader) (path : String) (bs : Bytes) : Data :=
  let s := match bs with
    | 239 :: 187 :: 191 :: rest => scan cfg rest {byte := 3}
    | _ => scan cfg bs {}
  {path, rows := s.rowsRev.reverse, offsets := s.startsRev.reverse, err := s.error}

def checkedSample : Bool :=
  let d := parse {} "-" (b "x,y\r\n1,\"a\nb\"\r\n3\r\n")
  d.rows == [[b "x", b "y"], [b "1", b "a\nb"]] &&
  d.offsets == [0,4] && d.err == "CSV error: record 2 (line: 3, byte: 13): found record with 1 fields, but the previous record has 2 fields"

end Xsv.Csv
