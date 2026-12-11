import LojitaCtx.Posix.Types
import Seven.Types
import Seven.Crypt
namespace Seven.ZipProtection
open LojitaCtx.Posix Seven.Types

inductive Cipher where
  | clear
  | legacy (password : String)
  | aes (password : String) (strength : Nat)
  deriving Inhabited

def Cipher.encrypted : Cipher → Bool
  | .clear => false
  | _ => true

def Cipher.legacyHeader : Cipher → Bool
  | .legacy _ => true
  | _ => false

def Cipher.aesStrength : Cipher → Option Nat
  | .aes _ k => some k
  | _ => none

def choose (o : Options) : Except String Cipher := do
  let v := (o.val? "-mem").getD "zipcrypto"
  let em := (if v.startsWith "=" then (v.drop 1).toString else v).toLower
  let ctor ← (match em with
    | "zipcrypto" => pure Cipher.legacy
    | "aes128" | "aes-128" => pure (fun p => Cipher.aes p 1)
    | "aes192" | "aes-192" => pure (fun p => Cipher.aes p 2)
    | "aes" | "aes256" | "aes-256" => pure (fun p => Cipher.aes p 3)
    | _ => throw "Unsupported encryption method" : Except String (String → Cipher))
  return ((o.val? "-p").map ctor).getD .clear

-- Bit 3 changes the traditional encryption header check from CRC to DOS time.
def checkByte (crc dt : Nat) (descriptor : Bool) : UInt8 :=
  (if descriptor then dt >>> 8 else crc >>> 24).toUInt8

def entropyError := "Insufficient ZIP encryption entropy"

def encryptPayload (cipher : Cipher) (seed packed : Bytes) (check : UInt8) : Except String Bytes := do
  if cipher.encrypted && seed.length != 32 then throw entropyError
  match cipher with
  | .clear => return packed
  | .legacy p => Seven.Crypt.zipEncrypt? p seed packed check
  | .aes p k => Seven.Crypt.winZipEncrypt p seed packed k

structure AesField where
  version : Nat
  strength : Nat
  method : Nat

-- 0x9901 is a little-endian TLV, with literal vendor ID bytes "AE".
def aesExtra (strength method : Nat) : Bytes :=
  [1,153,7,0,2,0,65,69,strength.toUInt8] ++ le 2 method

def parseAes (v : Array UInt8) : Except String AesField := do
  if v.size != 7 || getLE v 2 2 != 0x4541 then throw "Headers Error"
  let version := getLE v 0 2
  let k := getLE v 4 1
  let method := getLE v 5 2
  if (version != 1 && version != 2) || k < 1 || k > 3 || method == 99 then throw "Unsupported Method"
  return ⟨version,k,method⟩

-- Crypt verifies the password and authenticates ciphertext before returning
-- any compressed bytes. Normalize its diagnostics at the archive boundary.
def openPayload (c : Cipher) (body : Bytes) (check : UInt8) : Except String Bytes := do
  let result : Except String Bytes := match c with
    | .clear => .ok body
    | .legacy p => Seven.Crypt.zipDecrypt p body check
    | .aes p k => Seven.Crypt.winZipDecrypt p body k
  match result with
  | .ok bs => return bs
  | .error "Wrong password" => throw "Wrong password"
  | .error "WinZip AES authentication failed" => throw "CRC Failed"
  | .error "Unsupported Method" => throw "Unsupported Method"
  | .error _ => throw "Data Error"

def memberError (encrypted : Bool) (s : String) : String :=
  if encrypted && (s == "CRC Failed" || s == "Data Error") then
    s ++ " in encrypted file. Wrong password?"
  else s

end Seven.ZipProtection
