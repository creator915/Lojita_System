import Md.Types
import Md.Block
import Md.Inline
import Md.Escape
import Md.Table
import Md.Selector
namespace Md.Document
open Md.Types

def hooks : Md.Block.Hooks where
  normalize := Md.Inline.mergeAdjacent
  special := Md.Inline.special
  table := Md.Table.renderTable
  escape := Md.Escape.text

def fits (fuel : Nat) (ns : List Node) : Bool :=
  match fuel with
  | 0 => ns.all fun n => match n with | .txt _ => true | _ => false
  | d+1 => ns.all fun n => match n with | .txt _ => true | .el _ _ cs => fits d cs

def render (o : Options) (ns : List Node) : Except String String := do
  if !fits 512 ns then throw "error while parsing html: html: open stack of elements exceeds 512 nodes"
  let selected ← Md.Selector.apply o ns
  return Md.Block.markdown hooks o selected

end Md.Document
