import LojitaCtx.Posix.Types
namespace Age.Types

abbrev Data := List UInt8

def bytes (s : String) : Data := s.toUTF8.data.toList
def str (d : Data) : String := (String.fromUTF8? d.toByteArray).getD (String.ofList (d.map fun b => Char.ofNat b.toNat))

def natLE (d : Data) : Nat := d.foldr (fun b n => n * 256 + b.toNat) 0
def natBE (d : Data) : Nat := d.foldl (fun n b => n * 256 + b.toNat) 0
def toLE : Nat → Nat → Data
  | 0, _ => []
  | k+1, n => n.toUInt8 :: toLE k (n >>> 8)
def toBE (k n : Nat) : Data := (toLE k n).reverse

structure Stanza where
  typ : String
  args : List String
  body : Data
  deriving Repr, Inhabited

inductive Recipient where
  | x25519 (pub : Data)
  | sshEd (blob pub : Data)
  | sshRSA (blob : Data) (n e : Nat)
  | pq (pub : Data)
  | tag (pqMode : Bool) (pub : Data)
  | plugin (name value : String) (identity : Bool)
  deriving Inhabited, Repr

inductive Identity where
  | x25519 (secret : Data)
  | sshEd (blob pub seed : Data)
  | sshRSA (blob : Data) (n e d : Nat)
  | pq (seed : Data)
  | plugin (name value : String)
  | encryptedSSH (blob : Data) (keyType fileName : String)
  | encryptedAge (ciphertext : Data) (fileName : String)
  deriving Inhabited, Repr

inductive KeyArg where
  | recipient (value : String)
  | recFile (path : String)
  | idFile (path : String)
  | plugin (name : String)
  deriving Inhabited, Repr

structure Options where
  encrypt : Bool := false
  decrypt : Bool := false
  armor : Bool := false
  passphrase : Bool := false
  keys : List KeyArg := []
  input : Option String := none
  output : Option String := none
  deriving Inhabited, Repr

structure Notice where
  code : UInt32
  stdout : String := ""
  stderr : String := ""
  deriving Inhabited, Repr

def footer := "age: report unexpected or unhelpful errors at https://filippo.io/age/report\n"
def errorText (s : String) := "age: error: " ++ s ++ "\n" ++ footer
def err (s : String) : Notice := { code := 1, stderr := errorText s }

structure CryptoOps where
  sha256 : Data → Data
  hmac : Data → Data → Data
  hkdf : Data → Data → Data → Data
  aeadEnc : Data → Data → Data → Data
  aeadDec : Data → Data → Data → Option Data
  x25519 : Data → Data → Data

structure Parsed where
  stanzas : List Stanza
  authenticated : Data
  mac : Data
  stream : Data
  deriving Inhabited, Repr

end Age.Types
