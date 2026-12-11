import LuaVM.Types
import LuaVM.Chunk
import LuaVM.DumpBase
import LuaVM.DumpExpr
import LuaVM.DumpStmt
namespace LuaVM.Dump
open LuaVM.Types LuaVM.Chunk LuaVM.DumpBase LuaVM.DumpExpr LuaVM.DumpStmt

def generator : Nat → Gen
  | 0 => {expr := fun _ _ _ => throw "expression nesting too deep",
          stmt := fun _ => throw "statement nesting too deep",
          many := fun _ _ _ _ => throw "call nesting too deep"}
  | n+1 =>
    let sub := generator n
    {expr := exprStep sub, stmt := stmtStep sub, many := multiStep sub}

def sourceName (src : String) : String :=
  if src.startsWith "@" || src.startsWith "=" then src
  else if src == "(command line)" || src == "stdin" then "=" ++ src
  else "@" ++ src

-- A detached closure carries names and cell identities but not its enclosing
-- Proto. Reconstruct stack indices from lexical binding order, not cell IDs.
def outerDescs (cl : Closure) (names : Array String) : Except String (Array UpDesc) := do
  let slots := cl.env.reverse.zipIdx.reverse
  let mut ups := #[]
  for name in names do
    if cl.chunk && name == "_ENV" then ups := ups.push {parentLocal := 1, index := 0}
    else if let some (_,i) := slots.find? (fun x => x.1.1 == name) then
      if i >= 255 then throw "outer local slot out of range"
      ups := ups.push {parentLocal := 1, index := i}
    else if name == "_ENV" then ups := ups.push {index := 0}
    else throw ("unresolved outer name: " ++ name)
  return ups

def compile (cl : Closure) : Except String Proto := do
  let start := if cl.chunk then 0 else cl.line
  let outer := "_ENV" :: cl.env.map Prod.fst
  let init := mkBuilder cl.params cl.variadic (sourceName cl.source) start 0 outer
  let act : C Proto := do
    if cl.chunk then let _ ← upIndex "_ENV"
    startFn cl.params cl.variadic
    bodyWith (generator 512) cl.body
    finalize cl.chunk
  let (p,_) ← act.run init
  return {p with ups := ← outerDescs cl p.upNames}

def run (args : List Val) : M (List Val) := do
  let v := args.head?.getD .nil
  match v with
  | .fn i =>
    let some cl := (← get).funcs[i]? | failLua "unable to dump given function" "in function 'string.dump'"
    match compile cl with
    | .ok p => return [.str (LuaVM.Chunk.write p (Val.truth (args[1]?.getD Val.nil)))]
    | .error msg => failLua ("unable to dump given function: " ++ msg) "in function 'string.dump'"
  | _ => badLuaArg "string.dump" 1 "Lua function expected"

end LuaVM.Dump
