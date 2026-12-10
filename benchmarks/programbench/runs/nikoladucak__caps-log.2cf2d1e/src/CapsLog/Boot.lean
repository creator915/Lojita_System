import CapsLog.Types
import CapsLog.Runtime
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace CapsLog.Boot
open LojitaCtx.Posix CapsLog.Types CapsLog.Runtime

def args : Job (List String) := letI := workMonad; do
  return (← insist "arguments" (← request (.getAttr .args) hEnv)).map stringOf

def environment : Job Env := letI := workMonad; do
  let es ← insist "environment" (← request (.getAttr .environ) hEnv)
  return es.map fun (k,v) => (stringOf k, stringOf v)

def loadIni (home : String) (specified : Option String) : Job String := letI := workMonad; do
  let path := expandHome home (specified.getD "~/.caps-log/config.ini")
  match ← readOpt path false with
  | some bs =>
    match String.fromUTF8? bs.toByteArray with
    | some s => return s
    | none => throw ("Config is not valid UTF-8: " ++ path)
  | none =>
    if specified.isSome then throw ("Cannot find config: " ++ path)
    return ""

def diagnostic (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.toNat < 32 || (c.toNat >= 127 && c.toNat <= 159) then ' ' else c)

def result (program : Job UInt32) : Work UInt32 := letI := workMonad; do
  match ← program.run with
  | .ok status => return status
  | .error e =>
    let _ ← (console 2 ("caps-log: " ++ diagnostic e ++ "\n")).run
    return 1

end CapsLog.Boot
