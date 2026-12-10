import Fig.Types
import Fig.Control
import Fig.Decode
import Fig.Compose
import Fig.Lines
namespace Fig.Flow
open Fig.Types

structure Paragraph where
  lastBreak : Bool := false
  pending : Bool := false

-- One byte of lookahead is necessary for a paragraph-mode LF; its
-- replacement, like any other input byte, goes through the control tables.
private def paraByte (st : Paragraph × List UInt8) (b : UInt8) : Paragraph × List UInt8 :=
  let white := b == 32 || (b >= 9 && b <= 13)
  let acc := if st.1.pending then (if white then 10 else 32) :: st.2 else st.2
  let defer := b == 10 && !st.1.lastBreak
  (⟨b >= 10 && b <= 13, defer⟩, if defer then acc else b :: acc)

structure Stream where
  ctrl : Fig.Control.State
  de : Bool
  decoder : Fig.Decode.Decoder
  paragraph : Option Paragraph
  formatter : Fig.Lines.Formatter

def start (cfg : Config) (font : Font) (ctrl : Fig.Control.State) : Stream :=
  ⟨ctrl, cfg.german, Fig.Decode.start ctrl, if cfg.paragraph then some {} else none,
    Fig.Lines.start cfg font (Fig.Compose.add cfg font)⟩

def feed (s : Stream) (bs : List UInt8) : Stream × List UInt8 :=
  let (para,input) := match s.paragraph with
    | none => (none, bs)
    | some p =>
      let (p',r) := bs.foldl paraByte (p,[])
      (some p', r.reverse)
  let (decoder, chars) := Fig.Decode.feed s.ctrl s.de s.decoder input
  let (formatter, out) := Fig.Lines.feed s.formatter chars
  ({ s with decoder, formatter, paragraph := para }, out)

def finish (s : Stream) : List UInt8 :=
  let lastByte : List UInt8 := if s.paragraph.any (·.pending) then [32] else []
  let (d,c) := Fig.Decode.feed s.ctrl s.de s.decoder lastByte
  let tailChars := c ++ Fig.Decode.finish s.ctrl s.de d
  let (f,out) := Fig.Lines.feed s.formatter tailChars
  out ++ Fig.Lines.finish f

def message (s : Stream) (bs : List UInt8) : List UInt8 :=
  let (s',out) := feed s bs
  out ++ finish s'

end Fig.Flow
