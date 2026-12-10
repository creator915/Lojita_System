import Fblog.Types
import Fblog.LuaLex
import Fblog.LuaSyntax
import Fblog.LuaVM
import Fblog.LuaEval
namespace Fblog.Filter
open Fblog.Types

def luaName (key : String) : String :=
  String.ofList (key.toList.map fun c => if c.isAlpha then c else '_')

def hexChars (n : Nat) : String :=
  let rec go : Nat → Nat → List Char → List Char
    | 0, _, acc => acc
    | k+1, v, acc =>
      let acc := hexDigit (v%16)::acc
      if v < 16 then acc else go k (v/16) acc
  String.ofList (go 8 n [])

def debugEscape (c : Char) : String :=
  match c with
  | '\\' => "\\\\" | '"' => "\\\"" | '\n' => "\\n" | '\t' => "\\t" | '\r' => "\\r"
  | _ => if c.toNat == 0 then "\\0"
         else if c.toNat < 32 || (c.toNat ≥ 127 && c.toNat < 160) then "\\u{" ++ hexChars c.toNat ++ "}"
         else String.singleton c
def debugQuote (s : String) := "\"" ++ String.join (s.toList.map debugEscape) ++ "\""

def ordered (ps : List (String × J)) := ps.mergeSort (fun p q => p.1 ≤ q.1)

def luaEscape (c : Char) : String :=
  match c with
  | '\\' => "\\\\" | '"' => "\\\"" | '\'' => "\\'" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
  | _ => String.singleton c

def luaScalar : J → String
  | .bool b => toString b
  | .num s => s
  | .str s => "\"" ++ String.join (s.toList.map luaEscape) ++ "\""
  | _ => "\"unsupported\""

def luaValueAux : Nat → J → String
  | 0, _ => "\"unsupported\""
  | _+1, .arr xs => "{" ++ String.intercalate "," (xs.map luaScalar) ++ "}"
  | n+1, .obj ps => "{" ++ String.intercalate "," ((ordered ps).map fun (k,v) => luaName k ++ " = " ++ luaValueAux n v) ++ "}"
  | _+1, j => luaScalar j

def luaValue := luaValueAux 160

def assignments (raw : J) :=
  String.intercalate "\n" ((ordered raw.pairs).map (fun (k,v) => luaName k ++ " = " ++ luaValue v))

def failure (detail : String) : String :=
  let esc := String.singleton (Char.ofNat 27)
  esc ++ "[31mFailed to apply filter expression" ++ esc ++ "[0m: '" ++ detail ++ "'\n"
def syntaxFailure (chunk : String) (e : Fblog.LuaLex.SynErr) :=
  let msg := chunk ++ ":" ++ toString e.line ++ ": " ++ e.msg
  failure ("SyntaxError { message: " ++ debugQuote msg ++ ", incomplete_input: " ++ toString (msg.endsWith "<eof>") ++ " }")
def runtimeFailure (msg : String) := failure ("RuntimeError(" ++ debugQuote msg ++ ")")

def readFilter (s : String) (noImplicit : Bool) :=
  if noImplicit then
    match Fblog.LuaSyntax.parse ("return " ++ s) with
    | .ok expr => Except.ok expr
    | .error _ => Fblog.LuaSyntax.parse s
  else Fblog.LuaSyntax.parse ("return " ++ s ++ ";")

/-- Evaluate in a fresh, pure Lua environment for this record. The two strings are complete
    stdout and stderr contributions, including their line terminators. -/
def applyFilter (o : Opts) (raw : J) : String × String × Bool := Id.run do
  let some filter := o.filter | return ("","",true)
  let vars := assignments raw
  let out := if o.printLua then vars ++ "\n" else ""
  let initChunk := "src/filter.rs:20"
  let exprChunk := if o.noImplicit then "src/filter.rs:25" else "src/filter.rs:23"
  match Fblog.LuaSyntax.parse vars with
  | .error e => return (out,syntaxFailure initChunk e,false)
  | .ok ss =>
    let (res,vm) := Fblog.LuaEval.execute Fblog.LuaVM.initial initChunk ss
    if let .error e := res then return (out ++ vm.out,runtimeFailure e,false)
    match readFilter filter o.noImplicit with
    | .error e => return (out ++ vm.out,syntaxFailure exprChunk e,false)
    | .ok code =>
      let (res,vm) := Fblog.LuaEval.execute vm exprChunk code
      match res with
      | .ok vals => return (out ++ vm.out,"",(vals.headD .nil).truth)
      | .error e => return (out ++ vm.out,runtimeFailure e,false)

end Fblog.Filter
