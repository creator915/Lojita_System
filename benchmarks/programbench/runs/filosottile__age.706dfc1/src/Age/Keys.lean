import Age.Types
import Age.P256
import Age.KeyCodec
import Age.KeySSH
import Age.KeyPrivate
namespace Age.Keys
open Age.Types Age.KeyCodec

def validPlugin (name : String) : Bool :=
  !name.isEmpty && name.toList.all (fun c =>
    let n := c.toNat
    (n >= 65 && n <= 90) || (n >= 97 && n <= 122) || (n >= 48 && n <= 57) ||
    c == '+' || c == '-' || c == '.' || c == '_')

def bech32Encode := bechEncode

def pluginIdentity (name : String) : String :=
  bechEncode ("AGE-PLUGIN-" ++ name.toUpper ++ "-") []

def pluginRecipient (name : String) : Except String Recipient :=
  if validPlugin name then .ok (.plugin name (pluginIdentity name) true)
  else .error ("initializing " ++ quoted name ++ ": invalid plugin name: " ++ quoted name)

private def context (ctx : String) : Except String α → Except String α
  | .error msg => .error (ctx ++ msg)
  | .ok a => .ok a

-- An ML-KEM-768 public polynomial vector consists of pairs of little-endian
-- 12-bit coefficients, each with a unique encoding in [0, 3329).
private def reduced : Data → Bool
  | [] => true
  | a :: b :: c :: more =>
    a.toNat + 256*(b.toNat % 16) < 3329 &&
    b.toNat / 16 + 16*c.toNat < 3329 && reduced more
  | _ => false

private def mlkemVectorBytes : Nat := 3 * 384
private def mlkemKeyBytes : Nat := mlkemVectorBytes + 32

-- In both hybrid formats only the vector is packed coefficients. The final
-- 32 bytes of the ML-KEM key are an unrestricted seed, before the EC key.
private def canonicalVector (bs : Data) := reduced (bs.take mlkemVectorBytes)

private def nativePub (s want : String) (isPQ : Bool) : Except String Recipient := do
  let (hrp, bs) ← bechDecode s
  if hrp != want then throw s!"invalid type {quoted hrp}"
  if isPQ then
    if bs.length != mlkemKeyBytes + 32 || !canonicalVector bs then
      throw "invalid MLKEM768-X25519 public key"
    return .pq bs
  if bs.length != 32 then throw "invalid X25519 public key"
  return .x25519 bs

private def pluginPub (s : String) : Except String (String × Data) := do
  let (hrp, d) ← context "invalid recipient encoding: " (bechDecode s)
  if !hrp.startsWith "age1" then throw "invalid recipient prefix"
  let name := (hrp.drop 4).toString
  if !validPlugin name then throw ("invalid plugin name: " ++ quoted name)
  return (name,d)

private def tagPQPointError (point : Data) : String :=
  if point.head? != some 4 then "crypto/ecdh: invalid public key"
  else if natBE ((point.drop 1).take 32) >= Age.P256.p || natBE (point.drop 33) >= Age.P256.p then
    "invalid P256 element encoding"
  else "P256 point not on curve"

private def tagPub (s : String) : Except String Recipient := do
  let (name, pk) ← pluginPub s
  match name with
  | "tag" =>
    if pk.length != 33 then throw s!"invalid tag recipient public key size {pk.length}"
    if (Age.P256.parse pk).isNone then throw "invalid tag recipient public key: invalid P256 point encoding"
    return .tag false pk
  | "tagpq" =>
    let ctx := "invalid tagpq recipient public key: "
    if pk.length != mlkemKeyBytes + 65 then throw (ctx ++ "invalid public key size")
    if !canonicalVector pk then throw (ctx ++ "mlkem: invalid polynomial encoding")
    let point := pk.drop mlkemKeyBytes
    if (Age.P256.parse point).isNone then throw (ctx ++ tagPQPointError point)
    return .tag true pk
  | _ => throw s!"invalid type {quoted name}"

private def sshRecipient (s : String) : Except String Recipient := do
  let pk ← Age.KeySSH.authorized s
  Age.KeySSH.toRecipient pk

def parseRecipient (s : String) : Except String Recipient := do
  let ctx := "malformed recipient " ++ quoted s ++ ": "
  if s.startsWith "age1" then
    if s.startsWith "age1pq1" then return ← context ctx (nativePub s "age1pq" true)
    if s.startsWith "age1tag1" || s.startsWith "age1tagpq1" then return ← context ctx (tagPub s)
    if splitHrp s == "age" then return ← context ctx (nativePub s "age" false)
    let (name, _) ← pluginPub s
    return .plugin name s false
  if s.startsWith "ssh-" then return ← context ("malformed SSH recipient: " ++ quoted s ++ ": ") (sshRecipient s)
  throw ("unknown recipient type: " ++ quoted s)

private def sansCR (s : String) := if s.endsWith "\r" then (s.dropEnd 1).toString else s

private def lines (input : Data) := ((str input).splitOn "\n").map sansCR

private def apparentId (line : String) :=
  line.startsWith "AGE-SECRET-KEY-" || line.startsWith "AGE-PLUGIN-"

private def unsupportedSSHType? (line : String) : Option String :=
  match Age.KeySSH.authorized line with
  | .ok (.unsupported alg) => some alg
  | .ok (.rsa n _) => if Age.KeySSH.rsaTooSmall n then some "ssh-rsa" else none
  | _ => none

-- The warning stream is outside Except: a later bad line (or no supported
-- recipients at EOF) doesn't undo diagnostics from earlier lines.
def recipientFileReport (path : String) (bs : Data) : String × Except String (List Recipient) := Id.run do
  let q := quoted path
  let ctx := "failed to parse recipient file " ++ q ++ ": " ++ q ++ ": "
  let fail (ws : List String) (msg : String) : String × Except String (List Recipient) :=
    (String.join ws.reverse, .error (ctx ++ msg))
  let mut n := 0
  let mut out := []
  let mut warnings := []
  for line in lines bs do
    n := n+1
    if line.utf8ByteSize >= 65536 then return fail warnings "failed to read recipients file: bufio.Scanner: token too long"
    if line.isEmpty || line.startsWith "#" then continue
    match parseRecipient line with
    | .ok pk => out := pk :: out
    | .error _ =>
      if apparentId line then return fail warnings s!"error at line {n}: apparent identity found in recipients file"
      if let some alg := unsupportedSSHType? line then
        let w := s!"age: warning: recipients file {q}: ignoring unsupported SSH key of type {quoted alg} at line {n}\n"
        warnings := w :: warnings
        continue
      return fail warnings s!"malformed recipient at line {n}"
  if out.isEmpty then return fail warnings "no recipients found"
  return (String.join warnings.reverse, .ok out.reverse)

def recipientFile (path : String) (input : Data) : Except String (List Recipient × String) :=
  let (warnings, result) := recipientFileReport path input
  result.map (fun rs => (rs, warnings))

private def nativeId (s expected : String) (isPQ : Bool) : Except String Identity := do
  let (hrp, secret) ← bechDecode s
  if hrp != expected then throw s!"unknown type {quoted hrp.toUpper}"
  if isPQ then
    if secret.length != 32 then throw "invalid MLKEM768-X25519 secret key"
    return .pq secret
  if secret.length != 32 then throw "invalid X25519 secret key"
  return .x25519 secret

private def pluginId (s : String) : Except String Identity := do
  let (hrp, _) ← context "invalid identity encoding: " (bechDecode s)
  if !hrp.startsWith "age-plugin-" || !hrp.endsWith "-" then throw "invalid identity prefix"
  let name := ((hrp.drop 11).dropEnd 1).toString
  if !validPlugin name then throw ("invalid plugin name: " ++ quoted name)
  return .plugin name s

private def identityLine (s : String) : Except String Identity := do
  if s.startsWith "AGE-SECRET-KEY-PQ-1" then
    return ← context "malformed secret key: " (nativeId s "age-secret-key-pq-" true)
  if s.startsWith "AGE-SECRET-KEY-1" then
    return ← context "malformed secret key: " (nativeId s "age-secret-key-" false)
  if s.startsWith "AGE-PLUGIN-" then return ← pluginId s
  if s.startsWith "age1" then throw "apparent recipient found in identities file"
  throw "unknown identity type"

private def armorHeader := "-----BEGIN AGE ENCRYPTED FILE-----"
private def armorEnd := "-----END AGE ENCRYPTED FILE-----"

private def armorOK (ls : List String) : Except String Unit := do
  let mut rev := []
  let mut ended := false
  for line in ls.drop 1 do
    if ended then
      if !line.trimAscii.isEmpty then throw "trailing data"
    else if line == armorEnd then ended := true
    else if !line.isEmpty then rev := line :: rev
  if !ended then throw "unexpected EOF"
  let _ ← decode64 (bytes (String.join rev.reverse))
  return ()

def identityFile (path : String) (input : Data) : Except String (List Identity) := do
  let q := quoted path
  let readCtx := "reading " ++ q ++ ": "
  let ctx := readCtx ++ "failed to read " ++ q ++ ": "
  if (bytes "age-encryption.org/").isPrefixOf input then return [.encryptedAge input path]
  if (bytes armorHeader).isPrefixOf input then
    let _ ← context (ctx ++ "invalid armor: ") (armorOK (lines input))
    return [.encryptedAge input path]
  if (bytes "-----BEGIN ").isPrefixOf input then
    let id ← context (readCtx ++ "malformed SSH identity in " ++ q ++ ": ") (Age.KeyPrivate.parse path input)
    return [id]
  let mut n := 0
  let mut out := []
  for line in lines input do
    n := n+1
    if line.utf8ByteSize >= 65536 then throw (ctx ++ "failed to read identities file: bufio.Scanner: token too long")
    if line.isEmpty || line.startsWith "#" then continue
    let id ← context (ctx ++ s!"error at line {n}: ") (identityLine line)
    out := id :: out
  if out.isEmpty then throw (ctx ++ "no identities found")
  return out.reverse

end Age.Keys
