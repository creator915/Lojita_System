import LuaVM.ParseStmt
import LuaVM.ParseExpr
import LuaVM.ParseCore
import LuaVM.Lexer
import LuaVM.Types
namespace LuaVM.Parser
open LuaVM.Types LuaVM.Lexer LuaVM.ParseCore

private inductive Nonterminal where
  | exp (limit : Nat)
  | body

-- Cross-grammar recursion is on nesting depth. Each nested request is behind
-- consumed syntax (an operator, prefix delimiter, block opener, etc.). Flat
-- statements, suffixes, fields and left-associative chains use separate loops.
private def descend : Nat → Nonterminal → P Node
  | 0, _ => nearErr "invalid grammar progress"
  | n+1, g =>
    let r : Readers := {
      expr := fun p s => descend n (.exp p) s
      blockBody := fun s => descend n .body s
    }
    match g with
    | .exp p => ParseExpr.expression r p
    | .body => ParseStmt.block r

private def chunk (depth : Nat) : P Node := inScope do
  let tree ← descend depth .body
  unless (← look).kind == .eof do nearErr "<eof> expected"
  return tree

def parse (sourceName code : String) : Except String Node := do
  let ts := tokenize sourceName code
  match chunk (ts.size+1) {source := sourceName, tokens := ts} with
  | .ok tree _ => return tree
  | .error msg _ => throw msg

end LuaVM.Parser
