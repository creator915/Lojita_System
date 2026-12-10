import Yj.Types
import Yj.BytesText
import Yj.YamlFmtScalar
import Yj.Json
import Yj.Cli
import Yj.Convert
namespace Yj.YamlOut

open Yj.Types Yj.YamlFmtScalar

private structure KeyText where
  text : String
  simple : Bool

private abbrev FormatKey := Nat → String → Except String KeyText

private def block : Val → Bool
  | .arr xs => !xs.isEmpty
  | .obj kvs => !kvs.isEmpty
  | _ => false

private def simple : Val → Bool
  | .str s | .time s | .int s => simpleKey s
  | .arr xs => xs.isEmpty
  | .obj xs => xs.isEmpty
  | _ => true

private def textKey : FormatKey := fun col s => do
  if valueLiteral s then
    let (v,_) ← readLiteral false 0 s
    if simpleKey v then return ⟨doubleQuote v.toList ++ "\n", true⟩
    return ⟨literalText col v, false⟩
  return ⟨stringText col s, simpleKey s⟩

-- Keep literal events until all enclosing mappings have re-read their
-- values. A re-read can change the body to single-line text without losing
-- literal style. Everything else is already formatted; no YAML parser is
-- applied to ordinary scalars or to formatted keys.
private inductive Piece where
  | text (s : String)
  | lit (item shortKey : Bool) (col : Nat) (s : String)

private structure Doc where
  pieces : Array Piece := #[]
  hasLiteral : Bool := false

private def Doc.text (s : String) : Doc := ⟨#[.text s], false⟩

private def Doc.row (acc : Doc) (pre : String) (body : Doc) : Doc :=
  ⟨(acc.pieces.push (.text pre)) ++ body.pieces, acc.hasLiteral || body.hasLiteral⟩

private def Doc.readValue (d : Doc) : Except String Doc := do
  if !d.hasLiteral then return d
  let mut pieces : Array Piece := #[]
  let mut line := 0
  let mut hasLiteral := false
  for p in d.pieces do
    match p with
    | .text s =>
      pieces := pieces.push p
      line := line + s.toList.countP isBreak
    | .lit item shortKey col s =>
      let (v, next) ← readLiteral (item || shortKey) line s shortKey
      if v.isEmpty then pieces := pieces.push (.text "\"\"\n")
      else
        pieces := pieces.push (.lit item shortKey col v)
        hasLiteral := true
      line := next
  return ⟨pieces, hasLiteral⟩

private def Doc.halfMap (d : Doc) : Doc :=
  match d.pieces.toList with
  | [.lit i _ col s] => ⟨#[.lit i true col s],true⟩
  | _ => d

private def Doc.render (d : Doc) : String :=
  d.pieces.foldl (fun acc p => acc ++ match p with
    | .text s => s
    | .lit _ _ col s => literalText col s) ""

-- A node starts just after the calling event's indentation/indicator and
-- includes its terminating line break. Subsequent collection entries align
-- at col. For scalars col is the continuation column.
mutual
  private def node (keyFmt : FormatKey) (item half : Bool) (col : Nat) (v : Val) : Except String Doc :=
    match v with
    | .absent | .null => .ok (.text "null\n")
    | .bool b => .ok (.text (if b then "true\n" else "false\n"))
    | .int s | .time s => .ok (.text (s ++ "\n"))
    | .float s => .ok (.text (renderFloat s 'y' ++ "\n"))
    | .binary bs => .ok (.text (Yj.BytesText.yamlBinary (spaces col) bs))
    | .str s =>
      if valueLiteral s then .ok ⟨#[.lit item false col s], true⟩
      else .ok (.text (stringText col s))
    | .arr vs => if vs.isEmpty then .ok (.text "[]\n") else sequenceRows keyFmt half col {} vs
    | .obj kvs => if kvs.isEmpty then .ok (.text "{}\n") else mappingRows keyFmt half col {} kvs
  termination_by structural v

  private def sequenceRows (keyFmt : FormatKey) (half : Bool) (col : Nat) (acc : Doc)
      (xs : List Val) : Except String Doc :=
    match xs with
    | [] => .ok acc
    | x :: rest => do
      let body ← node keyFmt true (!half) (col+2) x
      let pre := if acc.pieces.isEmpty then "- " else spaces col ++ "- "
      sequenceRows keyFmt half col (acc.row pre body) rest
  termination_by structural xs

  private def mappingRows (keyFmt : FormatKey) (half : Bool) (col : Nat) (acc : Doc)
      (kvs : List (String × Val)) : Except String Doc :=
    match kvs with
    | [] => .ok acc
    | (k,v) :: rest => do
      let key ← keyFmt (col+2) k
      let value ← node keyFmt false false (col+2) v
      let value ← value.readValue
      let value := if half then value.halfMap else value
      let pad := if acc.pieces.isEmpty then "" else spaces col
      let label := if key.simple then (key.text.dropEnd 1).toString ++ ":"
        else "? " ++ key.text ++ spaces col ++ ":"
      let gap := if key.simple && block v then "\n" ++ spaces (col+2) else " "
      mappingRows keyFmt half col (acc.row (pad ++ label ++ gap) value) rest
  termination_by structural kvs
end

private def emit (keyFmt : FormatKey) (col : Nat) (v : Val) : Except String String :=
  (node keyFmt false false col v).map Doc.render

private def parsedKey (p : String → Except String Val) (opts : Opts) : Nat → FormatKey
  | 0 => textKey
  | n+1 => fun col s => do
      if !opts.n && special s then return ⟨renderFloat s 'y' ++ "\n",true⟩
      if !opts.k then return ← textKey col s
      match p s with
      | .error _ | .ok .absent => textKey col s
      | .ok .null => .error "Error writing YAML: reflect: call of reflect.Value.Set on zero Value"
      | .ok v =>
        let v := Yj.Convert.prepare ⟨'j','y',opts⟩ v
        return ⟨← emit (parsedKey p opts n) col v, simple v⟩

def write (opts : Opts) (v : Val) : Except String String :=
  let fmt : FormatKey := fun col s => parsedKey (Yj.Json.parse opts) opts (s.length+2) col s
  emit fmt (if block v then 0 else 2) v

end Yj.YamlOut
