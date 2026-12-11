import Hush.Types
import Hush.Runtime
import Hush.ExtraBytes
import Hush.ExtraJson
import Hush.ExtraOs
import Hush.Glob
import Hush.Raw
import LojitaCtx.Posix.Types
namespace Hush.Extra
open Hush.Types Hush.Runtime LojitaCtx.Posix

private def nullary (args : List Val) (p : Pos) (act : R Val) : R Val :=
  match args with
  | [] => act
  | _ => arityErr p args.length 0

private def unary (args : List Val) (p : Pos) (act : Val → R Val) : R Val :=
  match args with
  | [v] => act v
  | _ => arityErr p args.length 1

private def binary (args : List Val) (p : Pos) (act : Val → Val → R Val) : R Val :=
  match args with
  | [a,b] => act a b
  | _ => arityErr p args.length 2

private def asString (p : Pos) : Val → R String
  | .str s => pure s
  | v => typeErr p v "string"

private def asInt (p : Pos) : Val → R Int
  | .int n => pure n
  | v => typeErr p v "int"

private def stringArg (args : List Val) (p : Pos) (act : String → R Val) : R Val :=
  unary args p fun v => do act (← asString p v)

private def fromBytes (s : String) (r : Except String Bytes) : R Val :=
  match r with
  | .ok bs => pure (.str (unb bs))
  | .error msg => pure (.error msg (.str s))

private def pack (p : Pos) (v : Val) : R Val := do
  match ExtraJson.encode (← get) v with
  | .ok s => return .str s
  | .error _ => failAt p ("invalid value (" ++ render (← get) v true ++ "), expected nil, bool, byte, int, float, string, array or dict")

private def unpack (s : String) : R Val := do
  let st ← get
  match ExtraJson.decode st s with
  | .ok (v,heap) => set {st with heap}; return v
  | .error msg => return .error msg (.str s)

-- For command execution: pass this through to SpawnSpec.envOverride.
def envOverride := ExtraOs.envOverride

def call (name : String) (args : List Val) (p : Pos) : R Val :=
  let key := if name.startsWith "std." then (name.drop 4).toString else name
  match key with
  | "json.encode" => unary args p (pack p)
  | "json.decode" => stringArg args p unpack
  | "hex.encode" => stringArg args p fun s => pure (.str (ExtraBytes.hexEncode (b s)))
  | "hex.decode" => stringArg args p fun s => fromBytes s (ExtraBytes.hexDecode s)
  | "base64.encode" => stringArg args p fun s => pure (.str (ExtraBytes.base64Encode (b s)))
  | "base64.decode" => stringArg args p fun s => fromBytes s (ExtraBytes.base64Decode s)
  | "env" => stringArg args p ExtraOs.env
  | "cwd" => nullary args p ExtraOs.cwd
  | "cd" => stringArg args p ExtraOs.cd
  | "export" => binary args p fun k v => do ExtraOs.exportKV (← asString p k) (← asString p v)
  | "read" => nullary args p do
    let v ← ExtraOs.readLine true
    if let .str txt := v then
      if txt.toList.any Hush.Raw.marked then failAt p "stream did not contain valid UTF-8"
    return v
  | "sleep" => unary args p fun v => do
    let ms ← asInt p v
    if ms < 0 then failAt p ("invalid value (" ++ toString ms ++ "), expected positive integer")
     else
    ExtraOs.sleepNs (ms.toNat * 1000000)
  | "glob" => stringArg args p fun pat => do
      if pat.toList.any Hush.Raw.marked then return .error "Invalid pattern" .nil
      match ← liftM (Hush.Glob.paths pat).run with
      | .ok ns => newArray (ns.map Val.str)
      | .error msg => return .error "Invalid pattern" (.str msg)
  | "randseed" => unary args p fun v => do ExtraOs.reseed (← asInt p v)
  | "rand" => nullary args p ExtraOs.rand
  | "randint" => binary args p fun a b => do ExtraOs.randint (← asInt p a) (← asInt p b)
  | _ => failAt p ("unknown standard function " ++ name)

end Hush.Extra

