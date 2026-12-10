import Hck.Types
import LojitaCtx.Posix.Types
namespace Hck.Layout

open Hck.Types LojitaCtx.Posix

private def hexDigit (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 65 + 10)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 97 + 10)
  else none

-- Decode delimiter arguments, never the contents of a row. In particular a
-- hex escape denotes one byte, which need not be a UTF-8 character.
private def unescape : Bytes → Bytes
  | [] => []
  | b :: bs =>
    if b != 92 then b :: unescape bs
    else match bs with
      | [] => [92]
      | e :: rest =>
        match e with
        | 116 => 9 :: unescape rest
        | 110 => 10 :: unescape rest
        | 114 => 13 :: unescape rest
        | 48 => 0 :: unescape rest
        | 92 => 92 :: unescape rest
        | 120 =>
          match rest with
          | h :: l :: tail =>
            match hexDigit h, hexDigit l with
            | some hi, some lo => UInt8.ofNat (16 * hi + lo) :: unescape tail
            | _, _ => 92 :: e :: unescape (h :: l :: tail)
          | [h] => [92, e, h]
          | [] => [92, e]
        | _ => 92 :: e :: unescape rest

def inLiteral (cfg : Opts) : Bytes := unescape (bytes cfg.delimiter)

def outSeparator (cfg : Opts) : Bytes :=
  if cfg.literal && cfg.useInput then inLiteral cfg
  else match cfg.outDelim with
    | some s => unescape (bytes s)
    | none => [9]

-- Escape handling for regexes belongs to the regex parser, not unescape.
def regexSource (cfg : Opts) : String := cfg.delimiter

-- 'skip' counts bytes already matched by the successful prefix check. This
-- consumes the whole delimiter, without reconsidering overlapping matches.
private def splitLoop (first : UInt8) (suffix : Bytes) (widthAfterFirst : Nat) :
    Bytes → Nat → Bytes → List Bytes → List Bytes
  | [], _, fieldRev, fieldsRev => (fieldRev.reverse :: fieldsRev).reverse
  | _ :: rest, skip + 1, fieldRev, fieldsRev =>
    splitLoop first suffix widthAfterFirst rest skip fieldRev fieldsRev
  | b :: rest, 0, fieldRev, fieldsRev =>
    if b == first && suffix.isPrefixOf rest then
      splitLoop first suffix widthAfterFirst rest widthAfterFirst [] (fieldRev.reverse :: fieldsRev)
    else
      splitLoop first suffix widthAfterFirst rest 0 (b :: fieldRev) fieldsRev

def literalSplit (delim : Bytes) (row : Bytes) : List Bytes :=
  match delim with
  | [] => [] :: row.map (fun b => [b]) ++ [[]]
  | first :: suffix => splitLoop first suffix suffix.length row 0 [] []

-- Rows are buffered in reverse, so inspecting the byte preceding LF is
-- constant-time. In CRLF mode a bare LF is data but still ends the record.
def finishLine (crlf : Bool) (rowRev : Bytes) : Bytes :=
  if crlf then
    match rowRev with
    | 13 :: rest => rest.reverse
    | _ => (10 :: rowRev).reverse
  else rowRev.reverse

private def recordLoop (crlf strictEOF hasHeader : Bool) :
    Bytes → Bytes → List Bytes → Except String (List Bytes)
  | [], [], rowsRev => .ok rowsRev.reverse
  | [], rowRev, rowsRev =>
    if strictEOF && !(hasHeader && rowsRev.isEmpty) then .error "invalid data"
    else .ok (rowRev.reverse :: rowsRev).reverse
  | b :: rest, rowRev, rowsRev =>
    if b == 10 then
      recordLoop crlf strictEOF hasHeader rest [] (finishLine crlf rowRev :: rowsRev)
    else
      recordLoop crlf strictEOF hasHeader rest (b :: rowRev) rowsRev

def records (cfg : Opts) (bs : Bytes) : Except String (List Bytes) :=
  -- The fast single-byte LF case is selected by the argument spelling;
  -- e.g. an escaped tab is not a one-byte argument.
  let singleByte := match bytes cfg.delimiter with | [_] => true | _ => false
  let strictEOF := cfg.literal && !cfg.crlf && singleByte
  let hasHeader := !(cfg.headers.isEmpty && cfg.exHeaders.isEmpty)
  recordLoop cfg.crlf strictEOF hasHeader bs [] []

end Hck.Layout
