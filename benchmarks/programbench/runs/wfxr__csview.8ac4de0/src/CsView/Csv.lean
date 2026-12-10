import CsView.Types
namespace CsView.Csv

open CsView.Types

private inductive Phase where
  | recordStart | fieldStart | plain | quoted | afterQuote

private inductive Action where
  | skip (next : Phase)
  | copy (next : Phase)
  | endField
  | endRow

private def isTerm (b : UInt8) : Bool := b == 13 || b == 10

private def inPlain (delimiter b : UInt8) : Action :=
  if b == delimiter then .endField
  else if isTerm b then .endRow
  else .copy .plain

private def atField (delimiter b : UInt8) : Action :=
  if b == 34 then .skip .quoted else inPlain delimiter b

private def transition (phase : Phase) (delimiter b : UInt8) : Action :=
  match phase with
  | .recordStart =>
    -- Blank lines disappear, but the empty field after a delimiter does not.
    if isTerm b then .skip .recordStart else atField delimiter b
  | .fieldStart => atField delimiter b
  | .plain => inPlain delimiter b
  | .quoted => if b == 34 then .skip .afterQuote else .copy .quoted
  | .afterQuote =>
    -- Two quotes give one literal quote. Non-syntax after a closing quote
    -- is copied as an unquoted suffix instead of making the record invalid.
    if b == 34 then .copy .quoted else inPlain delimiter b

private structure Mark where
  byte : Nat := 0
  line : Nat := 1

private def Mark.advance (p : Mark) (b : UInt8) : Mark :=
  { byte := p.byte + 1, line := if b == 10 then p.line + 1 else p.line }

private def inRangeAt (bs : ByteArray) (i : Nat) (lo hi : UInt8) : Bool :=
  match bs[i]? with
  | some b => lo <= b && b <= hi
  | none => false

-- Used only on the error path. Walk the field in place: a large malformed
-- field need not be expanded into a list just to locate its invalid scalar.
private def validPrefix (bs : ByteArray) (i : Nat) : Nat :=
  if h : i < bs.size then
    let b := bs[i]
    if b < 0x80 then validPrefix bs (i + 1)
    else if b < 0xc2 then i
    else if b < 0xe0 then
      if inRangeAt bs (i+1) 0x80 0xbf then validPrefix bs (i + 2) else i
    else if b < 0xf0 then
      let lo := if b == 0xe0 then 0xa0 else 0x80
      let hi := if b == 0xed then 0x9f else 0xbf
      if inRangeAt bs (i+1) lo hi && inRangeAt bs (i+2) 0x80 0xbf then
        validPrefix bs (i + 3)
      else i
    else if b < 0xf5 then
      let lo := if b == 0xf0 then 0x90 else 0x80
      let hi := if b == 0xf4 then 0x8f else 0xbf
      if inRangeAt bs (i+1) lo hi && inRangeAt bs (i+2) 0x80 0xbf &&
          inRangeAt bs (i+3) 0x80 0xbf then
        validPrefix bs (i + 4)
      else i
    else i
  else i
termination_by bs.size - i
decreasing_by all_goals omega

private def decodeRow (fields : Array ByteArray) : Except (Nat × Nat) Row := do
  let mut row : Row := #[]
  for f in fields do
    let some s := String.fromUTF8? f
      | throw (row.size, validPrefix f 0)
    row := row.push s
  return row

private structure RecordInfo where
  index : Nat := 0
  width : Option Nat := none
  origin : Mark := {}

private def finishRow (info : RecordInfo) (fields : Array ByteArray) : Except String Row :=
  let width := info.width.getD fields.size
  -- Width is a byte-record check: it takes precedence over a UTF-8 error.
  if fields.size != width then
    .error s!"csview: CSV error: record {info.index} (line: {info.origin.line}, byte: {info.origin.byte}): found record with {fields.size} fields, but the previous record has {width} fields\n"
  else
    match decodeRow fields with
    | .error (f, i) =>
      .error s!"csview: CSV parse error: record {info.index} (line {info.origin.line}, field: {f}, byte: {info.origin.byte}): invalid utf-8: invalid UTF-8 in field {f} near byte index {i}\n"
    | .ok row => .ok row

private inductive Preamble where
  | fresh | ef | efbb | past

-- 'none' confirms the full initial BOM. Until then its bytes also go through
-- the ordinary CSV transitions: on mismatch or early EOF there is nothing to
-- replay. Neither EF nor BB can terminate a record, even as a delimiter.
private def Preamble.step (b : UInt8) : Preamble → Option Preamble
  | .fresh => some (if b == 0xef then .ef else .past)
  | .ef => some (if b == 0xbb then .efbb else .past)
  | .efbb => if b == 0xbf then none else some .past
  | .past => some .past

private structure Pending where
  preamble : Preamble := .fresh
  phase : Phase := .recordStart
  info : RecordInfo := {}
  pos : Mark := {}
  fields : Array ByteArray := #[]
  buf : ByteArray := ByteArray.empty
  deriving Inhabited

/-- The live state holds only the unfinished record and stream metadata. -/
inductive Decoder where
  | reading (pending : Pending)
  | done
  | failed (message : String)
  deriving Inhabited

def start : Decoder := .reading {}

private def rejected (rows : Array Row) (msg : String) : Decoder × Parsed :=
  (.failed msg, { rows, error := some msg })

private def endChunk (eof : Bool) (s : Pending) (rows : Array Row) : Decoder × Parsed :=
  if !eof then (.reading s, { rows })
  else
    match s.phase with
    | .recordStart => (.done, { rows })
    | _ =>
      match finishRow s.info (s.fields.push s.buf) with
      | .error msg => rejected rows msg
      | .ok row => (.done, { rows := rows.push row })

private def scan (delimiter : UInt8) (data : ByteArray) (eof : Bool) (i : Nat)
    (s : Pending) (rows : Array Row) : Decoder × Parsed :=
  if h : i < data.size then
    let b := data[i]
    let pos := s.pos.advance b
    match s.preamble.step b with
    | none =>
      -- Discard the tentative fields, but count all three BOM bytes.
      scan delimiter data eof (i+1) { info := s.info, pos, preamble := .past } rows
    | some preamble =>
      match transition s.phase delimiter b with
      | .skip phase =>
        scan delimiter data eof (i+1) { s with pos, preamble, phase } rows
      | .copy phase =>
        scan delimiter data eof (i+1) { s with pos, preamble, phase, buf := s.buf.push b } rows
      | .endField =>
        let next := { s with
          pos, preamble, phase := .fieldStart
          fields := s.fields.push s.buf
          buf := ByteArray.empty }
        scan delimiter data eof (i+1) next rows
      | .endRow =>
        match finishRow s.info (s.fields.push s.buf) with
        | .error msg => rejected rows msg
        | .ok row =>
          -- Snapshot after the terminator, before the LF of CRLF and before
          -- any blank lines skipped on the way to the next nonempty record.
          let info : RecordInfo := ⟨s.info.index + 1, some row.size, pos⟩
          scan delimiter data eof (i+1) { info, pos, preamble := .past } (rows.push row)
  else endChunk eof s rows
termination_by data.size - i
decreasing_by all_goals omega

/-- Feed consecutive chunks with a single delimiter. Each call returns just
the newly completed rows. EOF flushes the last field/record; after EOF or
error no further rows are accepted, and a terminal error remains available. -/
def feed (delimiter : UInt8) (st : Decoder) (data : ByteArray) (eof : Bool) : Decoder × Parsed :=
  match st with
  | .reading s => scan delimiter data eof 0 s #[]
  | .done => (.done, {})
  | .failed msg => rejected #[] msg

def parse (delimiter : UInt8) (input : List UInt8) : Parsed :=
  (feed delimiter start ⟨input.toArray⟩ true).2

end CsView.Csv
