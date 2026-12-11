import Hush.RegexBridge
import Hush.Async
import Hush.Types
import Hush.Runtime
import Hush.Engine
import Hush.Extra
import Hush.Builtins
import Hush.Command
import Hush.CmdPlan
import Hush.Cli
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Hush.Bridge
open Hush.Types Hush.Runtime Hush.Engine LojitaCtx.Posix

def wordAtom (s : St) (v : Val) : Except String String :=
  match v with
  | .nil => .ok ""
  | .byte x => .ok (unb [x])
  | .str _ | .int _ | .float _ | .bool _ => .ok (render s v)
  | _ => .error (Command.typeError (render s v true))

def resolver (s : St) (name : String) : Except String (List String) := do
  let v := lookup s name
  match v with
  | .arr id => (obj s id).items.mapM (wordAtom s)
  | _ => return [← wordAtom s v]

def issueContext (file : String) (issue : CmdPlan.Problem) : R Val :=
  newDict [("status",.int issue.status), ("pos",.str (Command.position file issue.pos))]

def response (r : Command.CmdResult) (file : String) (capture : Bool) : R Val := do
  if r.message == "\x00exec" then throw (.quit (UInt32.ofNat r.status))
  if r.message == "\x00alias" then
    liftM (Cli.directWrite 2 "\nthread 'main' (7) panicked at src/runtime/command/exec/mod.rs:171:28:\nnot yet implemented\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" : FreeSys CoreCaps Unit)
    throw (.quit 101)
  if !r.panic.isEmpty then throw (.panic r.panic)
  let fields := [("stdout",Val.str r.out),("stderr",Val.str r.err)]
  match r.failures with
  | [] => if capture then newDict fields else pure .nil
  | first::rest =>
    let (msg,ctx) ← if rest.isEmpty then do
        let ctx ← issueContext file first
        pure (first.message, ctx)
      else do
        let values ← r.failures.mapM fun issue => do
          let d ← issueContext file issue
          pure (Val.error issue.message d)
        pure ("Some commands failed in the block", ← newArray values)
    if capture then return .error msg (← newDict (fields ++ [("error",ctx)]))
    else return .error msg ctx

def runCommand (cmd : Node) : R Val := do
  let s ← get
  let env ← Extra.envOverride
  if cmd.val == "&{" then
    match ← liftM (Async.start cmd (resolver s) s.file env) with
    | .error msg => return ← failAt cmd.pos msg
    | .ok h =>
      modify fun st => {st with active := h::st.active}
      let id ← alloc {items := [.int h.1,.int h.2,.str s.file]}
      return ← newDict [("join",.iter "cmd.join" id)]
  let rep ← liftM (Command.runChecked cmd (resolver s) s.file env)
  response rep s.file (cmd.val == "${")

def joinJob (i : Nat) (p : Pos) : R Val := do
  let s ← get
  let [.int child,.int fd,.str file] := (obj s i).items
    | failAt p "attempt to call join more than once"
  let h := (child.toNat,fd.toNat)
  putObj i {}
  modify fun st => {st with active := st.active.erase h}
  response (← liftM (Async.join h)) file false

def extraNames := ["std.env","std.cwd","std.cd","std.export","std.read","std.sleep","std.glob","std.randint","std.rand","std.randseed","std.regex"]
def runBuiltin (name : String) (args : List Val) (p : Pos) : R Val :=
  if name == "std.regex" || name.startsWith "std.regex<" then RegexBridge.call name args p
  else if name == "std.export" then do
    if let [.str "",.str value] := args then
      if !value.contains '\x00' then
        liftM (Cli.directWrite 2 ("\nthread 'main' (7) panicked at /rustc/ded5c06cf21d2b93bffd5d884aa6e96934ee4234/library/std/src/env.rs:361:9:\nfailed to set environment variable `\u0022\u0022` to `" ++ rustQuote value ++ "`: Invalid argument (os error 22)\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n") : FreeSys CoreCaps Unit)
        throw (.quit 101)
    Extra.call name args p
  else if name == "std.randint" then do
    if let [.int lo,.int hi] := args then
      if hi < lo then
        liftM (Cli.directWrite 2 "\nthread 'main' (7) panicked at /usr/local/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rand-0.8.5/src/rng.rs:134:9:\ncannot sample empty range\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" : FreeSys CoreCaps Unit)
        throw (.quit 101)
    Extra.call name args p
  else if extraNames.contains name || name.startsWith "std.base64." || name.startsWith "std.hex." || name.startsWith "std.json."
  then Extra.call name args p
  else Builtins.call name args p

end Hush.Bridge
