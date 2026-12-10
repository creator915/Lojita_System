import Grex.Types
import Grex.Tokens
import Grex.Repeat
import Grex.Ranges
import Grex.Algebra
import Grex.Automaton
import Grex.Render
import Grex.Match
import Grex.Diagnostics
namespace Grex.Generate
open Grex.Types

def shortlex (a b : String) : Bool :=
  a.utf8ByteSize < b.utf8ByteSize || (a.utf8ByteSize == b.utf8ByteSize && decide (a ≤ b))

def distinct (prev : Option String) : List String → List String
  | [] => []
  | s::ss => if prev == some s then distinct prev ss else s :: distinct (some s) ss

def samples (cfg : Config) (words : List String) : List String :=
  distinct none ((words.map (Tokens.normalize cfg)).mergeSort shortlex)

def build (cfg : Config) (ss : List (List Piece)) (reduce : Bool) : Regex :=
  if cfg.repetitions && ss.length > 1 then
    Automaton.solve (Algebra.union cfg) Algebra.concat (Ranges.build ss) reduce
  else Automaton.compile (Algebra.union cfg) Algebra.concat ss reduce

def listChoice : List Regex → Regex
  | [] => .eps
  | [r] => r
  | r :: rs => .alt r (listChoice rs)

def generate (cfg : Config) (words : List String) : Except String String :=
  let inputs := samples cfg words
  let sequences := inputs.map (fun s => Repeat.compress cfg (Tokens.tokenizeNormalized cfg s))
  let r := build cfg (sequences.filter (!·.isEmpty)) true
  match Grex.Diagnostics.syntaxPanic? cfg r with
  | some message => .error message
  | none =>
    let final := if cfg.startAnchor || cfg.endAnchor || inputs.all (Match.oneMatch cfg r) then r
      else
        let retry := build cfg sequences false
        if !cfg.verbose && inputs.all (Match.oneMatch cfg retry) then retry
        else
          let ranked := sequences.mergeSort (fun a b => b.length ≤ a.length)
          listChoice (ranked.map Algebra.ofPieces)
    let rendered := Render.render cfg final
    -- The explicit-alternatives fallback retains its outer parentheses even
    -- for a single branch. In extended mode a grouped repeated literal adds
    -- layout newlines to the unanchored validation expression.
    if cfg.verbose && !cfg.startAnchor && !cfg.endAnchor && cfg.repetitions &&
        inputs.length == 1 && (rendered.splitOn "\n").length > 2 then
      .ok (Render.render cfg final true)
    else .ok rendered

end Grex.Generate
