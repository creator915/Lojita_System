import Age.Types
import Age.KeyCodec
import Age.KeyEd
namespace Age.KeySSH
open Age.Types Age.KeyCodec

def getU32 (d : Data) : Except String (Nat × Data) :=
  match d with
  | a :: b :: c :: e :: more => .ok (natBE [a,b,c,e], more)
  | _ => .error "ssh: short read"

def getFrame (d : Data) : Except String (Data × Data) := do
  let (n, rest) ← getU32 d
  if rest.length < n then throw "ssh: short read"
  return (rest.take n, rest.drop n)

def frame (d : Data) := toBE 4 d.length ++ d

def getNat (d : Data) : Except String (Nat × Data) := do
  let (ns, rest) ← getFrame d
  if ns.headD 0 >= 128 then throw "ssh: negative mpint"
  return (natBE ns, rest)

def mpint (n : Nat) : Data :=
  if n == 0 then frame [] else
    let d := toBE (n.log2 / 8 + 1) n
    frame (if d.headD 0 >= 128 then 0 :: d else d)

def edBlob (pk : Data) := frame (bytes "ssh-ed25519") ++ frame pk
def rsaBlob (n e : Nat) := frame (bytes "ssh-rsa") ++ mpint e ++ mpint n

inductive Pub where
  | ed (pk : Data)
  | rsa (n e : Nat)
  | unsupported (alg : String)
  deriving Inhabited, Repr

def algName : Pub → String
  | .ed _ => "ssh-ed25519"
  | .rsa .. => "ssh-rsa"
  | .unsupported alg => alg

private def ecAlg (alg : String) :=
  ["ecdsa-sha2-nistp256", "ecdsa-sha2-nistp384", "ecdsa-sha2-nistp521",
   "sk-ecdsa-sha2-nistp256@openssh.com"].contains alg

private def ecPointOK (name : Data) (point : Data) : Bool := Id.run do
  let (p,b,w) : Nat × Nat × Nat :=
    if name == bytes "nistp256" then
      (0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff,
       0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b,32)
    else if name == bytes "nistp384" then
      (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff,
       0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef,48)
    else (2^521-1,0x51953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00,66)
  if point.length != 1 + 2*w || point.headD 0 != 4 then return false
  let x := natBE ((point.drop 1).take w)
  let y := natBE (point.drop (1+w))
  return x < p && y < p && y*y % p == ((x*x % p)*x + b + 3*p - 3*x) % p

private def stripCert (alg : String) : String :=
  let s := (alg.dropEnd "-cert-v01@openssh.com".length).toString
  if s.startsWith "sk-" then s ++ "@openssh.com" else s

private def frames : Nat → Data → Except String Data
  | 0, d => .ok d
  | k+1, d => do frames k (← getFrame d).2

private def fields (alg : String) (ds : Data) : Except String (Pub × Data) := do
  if alg == "ssh-rsa" then
    let (e, r₁) ← getNat ds
    let (n, r₂) ← getNat r₁
    if e >= 2^24 then throw "ssh: exponent too large"
    if e < 3 || e % 2 == 0 then throw "ssh: incorrect exponent"
    return (.rsa n e, r₂)
  if alg == "ssh-ed25519" || alg == "sk-ssh-ed25519@openssh.com" then
    let (pk, rest) ← getFrame ds
    if pk.length != 32 then throw s!"ssh: invalid size {pk.length} for Ed25519 public key"
    if alg == "ssh-ed25519" then return (.ed pk, rest)
    return (.unsupported alg, (← getFrame rest).2)
  if ecAlg alg then
    let (name, r₁) ← getFrame ds
    let (point, r₂) ← getFrame r₁
    let w := if name == bytes "nistp256" then 32 else if name == bytes "nistp384" then 48
      else if name == bytes "nistp521" then 66 else 0
    if w == 0 || !alg.contains (str name) then throw s!"ssh: unsupported curve {quoted (str name)}"
    if !ecPointOK name point then throw "ssh: invalid curve point"
    if alg.startsWith "sk-" then return (.unsupported alg, (← getFrame r₂).2)
    return (.unsupported alg, r₂)
  if alg == "ssh-dss" then return (.unsupported alg, ← frames 4 ds)
  throw s!"ssh: unknown key algorithm: {alg}"

private def certTail (d : Data) : Except String Data := do
  if d.length < 12 then throw "ssh: short read"
  let r ← frames 2 (d.drop 12)
  if r.length < 16 then throw "ssh: short read"
  frames 5 (r.drop 16)

def readPublic (blob : Data) : Except String Pub := do
  let (name, ds) ← getFrame blob
  let alg := str name
  if alg.endsWith "-cert-v01@openssh.com" then
    let (_, r₁) ← getFrame ds
    let (_, r₂) ← fields (stripCert alg) r₁
    if !(← certTail r₂).isEmpty then throw "ssh: trailing junk in public key"
    return .unsupported alg
  let (pk, rest) ← fields alg ds
  if !rest.isEmpty then throw "ssh: trailing junk in public key"
  return pk

def rsaTooSmall (n : Nat) : Bool := n < 2^2047

def toRecipient : Pub → Except String Recipient
  | .ed pub =>
    if Age.KeyEd.validPoint pub then .ok (.sshEd (edBlob pub) pub)
    else .error "invalid Ed25519 public key: edwards25519: invalid point encoding"
  | .rsa n e =>
    if rsaTooSmall n then .error "RSA key size is too small"
    else .ok (.sshRSA (rsaBlob n e) n e)
  | .unsupported alg => .error s!"unsupported SSH key type: {quoted alg}"

-- The outer key type in an authorized_keys line is advisory. Select and
-- decode the RFC 4253 public-key blob, allowing one OpenSSH options field.
private def words (s : String) : List String := Id.run do
  let mut quote := false
  let mut escape := false
  let mut word := []
  let mut acc := []
  for c in s.toList do
    if !quote && (c == ' ' || c == '\t') then
      if !word.isEmpty then
        acc := String.ofList word.reverse :: acc
        word := []
    else
      if escape then escape := false
      else if c == '\\' then escape := true
      else if c == '"' then quote := !quote
      word := c :: word
  if !word.isEmpty then acc := String.ofList word.reverse :: acc
  return acc.reverse

private def keyWord (s : String) : Except String Pub := do
  readPublic (← decode64 (bytes s))

def authorized (s : String) : Except String Pub := do
  let mut lastErr := ""
  for l in s.splitOn "\n" do
    let line := l.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    match words line with
    | _ :: v :: more =>
      match keyWord v with
      | .ok pk => return pk
      | .error err => lastErr := err
      if let w :: _ := more then
        match keyWord w with
        | .ok pk => return pk
        | .error err => lastErr := err
    | _ => pure ()
  if lastErr.isEmpty then throw "ssh: no key found"
  throw ("ssh: no key found; last parsing error for ignored line: " ++ lastErr)

end Age.KeySSH
