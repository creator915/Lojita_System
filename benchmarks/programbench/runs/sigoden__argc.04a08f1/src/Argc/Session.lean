import Argc.Types
import Argc.Actions
import Argc.Front
import LojitaCtx.Posix.Types
namespace Argc.Session

open Argc.Types Argc.Actions Argc.Front LojitaCtx.Posix

def getDotenv (src : String) : Env := (src.splitOn "\n").foldl (fun acc line =>
  let t := line.trimAscii.toString
  let parts := t.splitOn "="
  let key := (parts.head?.getD "").trimAscii.toString
  if t.startsWith "#" || key.isEmpty || parts.length < 2 then acc else
  let raw := (String.intercalate "=" (parts.drop 1)).trimAscii.toString
  let v := if raw.length ≥ 2 && ((raw.startsWith "'" && raw.endsWith "'") || (raw.startsWith "\"" && raw.endsWith "\""))
           then ((raw.drop 1).dropEnd 1).toString else raw
  (key,v) :: acc) []

def withEnv (cfg : Config) (cmd : Cmd) (k : Env → Job) : Job :=
  if let some p := cmd.getMeta "dotenv" then
    .ask (.read (if p.isEmpty then ".env" else p)) (fun | .ok data => k (cfg.env ++ getDotenv (string data)) | _ => k cfg.env)
  else k cfg.env

private def sextet (c : Char) : Option Nat :=
  if 'A' ≤ c && c ≤ 'Z' then some (c.toNat-65)
  else if 'a' ≤ c && c ≤ 'z' then some (c.toNat-97+26)
  else if c.isDigit then some (c.toNat-48+52)
  else if c == '+' then some 62 else if c == '/' then some 63 else none

private def decode : List Char → Option Bytes
  | [] => some []
  | [a,b,'=','='] => do
    let i ← sextet a
    let j ← sextet b
    guard (j%16 == 0)
    return [(i*4+j/16).toUInt8]
  | [a,b,c,'='] => do
    let i ← sextet a
    let j ← sextet b
    let k ← sextet c
    guard (k%4 == 0)
    return [(i*4+j/16).toUInt8,(j*16+k/4).toUInt8]
  | a :: b :: c :: d :: rest => do
    let i ← sextet a
    let j ← sextet b
    let k ← sextet c
    let l ← sextet d
    let tailBytes ← decode rest
    return (i*4+j/16).toUInt8 :: (j*16+k/4).toUInt8 :: (k*64+l).toUInt8 :: tailBytes
  | _ => none

def evalParallel (args : List String) (env : Env) : String :=
  if args.isEmpty then "echo 'Error: No parallel command'\nexit 1\n"
  else string ((decode ((getKV env "ARGC_VARS").getD "").toList).getD []) ++
    String.intercalate " " (args.map shQuote) ++ "\n"

end Argc.Session
