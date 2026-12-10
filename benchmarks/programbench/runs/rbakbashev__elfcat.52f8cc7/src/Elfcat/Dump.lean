import Elfcat.Types
namespace Elfcat.Dump

open Elfcat.Types

private def row (data : ByteArray) (off count : Nat) : String := Id.run do
  let mut hx := ""
  let mut ascii := ""
  for i in [:count] do
    let b := byteAt data (off + i)
    if i != 0 then hx := hx.push ' '
    hx := (hx.push (hexDigit (b / 16))).push (hexDigit b)
    ascii := ascii.push (if 32 ≤ b ∧ b ≤ 126 then Char.ofNat b else '.')
  return "<div class=\"hex-row\" data-off=\"" ++ toString off ++ "\"><span class=\"address\">" ++
    hexPad 8 off ++ "</span> <span class=\"hex\">" ++ hx ++ "</span> <span class=\"ascii\">" ++
    escapeHtml ascii ++ "</span></div>"

/-- Render the 16-byte rows in `[start, min stop f.data.size)`. An empty
    interval or a non-16-aligned start emits nothing. No wrapper, newline,
    padding or per-byte tags. Each `div.hex-row` has decimal `data-off`;
    its three spans are separated by single spaces. `.address` is lowercase
    hex (at least eight digits); byte i begins at character 3*i in `.hex`
    and character i in the decoded `.ascii` text node. Use white-space: pre
    on the spans to preserve printable spaces. -/
def chunk (f : ElfFile) (start stop : Nat) : String := Id.run do
  let limit := min stop f.data.size
  if start ≥ limit || start % 16 != 0 then return ""
  let mut out := ByteArray.empty
  for off in [start:limit:16] do
    let part := (row f.data off (min 16 (limit - off))).toUTF8
    -- Append into one growable buffer, requesting spare capacity on resize.
    out := part.copySlice 0 out out.size part.size false
  -- All slices are whole UTF-8 strings. Decode once, not once per append.
  return (String.fromUTF8? out).getD ""

end Elfcat.Dump
