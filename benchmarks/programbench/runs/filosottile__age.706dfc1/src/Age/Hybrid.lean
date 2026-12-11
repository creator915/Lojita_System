import Age.Types
import Age.Native
import Age.Keccak
import Age.P256
namespace Age.Hybrid
open Age.Types

structure Kems where
  publicKey : Data → Data
  encaps : Data → Data → Option (Data × Data)
  decaps : Data → Data → Data

def pqId := 0x647a
def p256Id := 0x0010
def tagPqId := 0x0050
def suite (id : Nat) : Data := bytes "HPKE" ++ toBE 2 id ++ [0,1,0,3]

def labelExtract (c : CryptoOps) (sid salt : Data) (label : String) (ikm : Data) :=
  c.hmac salt (bytes "HPKE-v1" ++ sid ++ bytes label ++ ikm)

def expand (c : CryptoOps) (sid prk : Data) (label : String) (info : Data) (len : Nat) :=
  (c.hmac prk (toBE 2 len ++ bytes "HPKE-v1" ++ sid ++ bytes label ++ info ++ [1])).take len

def keyNonce (c : CryptoOps) (id : Nat) (ss : Data) (info : Data) : Data × Data :=
  let sid := suite id
  let context := [0] ++ labelExtract c sid [] "psk_id_hash" [] ++ labelExtract c sid [] "info_hash" info
  let sec := labelExtract c sid ss "secret" []
  (expand c sid sec "key" context 32, expand c sid sec "base_nonce" context 12)

def xwingLabel : Data := [92,46,47,47,94,92]
def pqExpand (c : CryptoOps) (m : Kems) (seed : Data) : Data × Data × Data :=
  let s := Keccak.shake256 seed 96
  let sk := s.drop 64
  (s.take 64,sk,m.publicKey (s.take 64) ++ Native.publicX c sk)
def pqPublic (c : CryptoOps) (m : Kems) (seed : Data) := (pqExpand c m seed).2.2

def wrapPQ (c : CryptoOps) (m : Kems) (b64 : Data → String) (pk fk rnd : Data) : Except String Stanza := do
  let some (ssPQ,ctPQ) := m.encaps (pk.take 1184) (rnd.take 32) | throw "invalid ML-KEM encapsulation key"
  let xpk := pk.drop 1184
  let ev := (rnd.drop 32).take 32
  let epk := Native.publicX c ev
  let dh := c.x25519 ev xpk
  if dh.all (· == 0) then throw "crypto/ecdh: bad X25519 remote ECDH input: low order point"
  let secret := Keccak.hash256 (ssPQ ++ dh ++ epk ++ xpk ++ xwingLabel)
  let (key,nonce) := keyNonce c pqId secret (bytes "age-encryption.org/mlkem768x25519")
  return ⟨"mlkem768x25519",[b64 (ctPQ ++ epk)],c.aeadEnc key nonce fk⟩

def unwrapPQ (c : CryptoOps) (m : Kems) (dec : String → Option Data)
    (seed : Data) (st : Stanza) : Except String (Option Data) := do
  if st.typ != "mlkem768x25519" then return none
  let [arg] := st.args | throw "invalid mlkem768x25519 recipient block"
  let some ct := dec arg | throw ("failed to parse mlkem768x25519 recipient: illegal base64 data at input byte " ++ toString (Native.badB64At arg))
  if ct.length != 1120 then throw "invalid mlkem768x25519 recipient: invalid encapsulated key size"
  if st.body.length != 32 then throw "encrypted value has unexpected length"
  let (pseed,xsk,pk) := pqExpand c m seed
  let epk := ct.drop 1088
  let dh := c.x25519 xsk epk
  if dh.all (· == 0) then throw "invalid mlkem768x25519 recipient: crypto/ecdh: bad X25519 remote ECDH input: low order point"
  let ssPQ := m.decaps pseed (ct.take 1088)
  if ssPQ.length != 32 || pk.length != 1216 then throw "invalid ML-KEM key"
  let ss := Keccak.hash256 (ssPQ ++ dh ++ epk ++ pk.drop 1184 ++ xwingLabel)
  let (key,nonce) := keyNonce c pqId ss (bytes "age-encryption.org/mlkem768x25519")
  return c.aeadDec key nonce st.body

def wrapTag (c : CryptoOps) (m : Kems) (b64 : Data → String) (hybrid : Bool) (pk fk rnd : Data) :
    Except String Stanza := do
  let dhPk := if hybrid then pk.drop 1184 else pk
  let some (epk,dh,pkU) := P256.agreement dhPk (rnd.drop 32) | throw "invalid P-256 public key"
  let name := if hybrid then "mlkem768p256tag" else "p256tag"
  let info := bytes ("age-encryption.org/" ++ name)
  let (enc,ss) ← (if hybrid then do
    let some (ssPQ,ctPQ) := m.encaps (pk.take 1184) (rnd.take 32) | throw "invalid ML-KEM encapsulation key"
    pure (ctPQ ++ epk, Keccak.hash256 (ssPQ ++ dh ++ epk ++ pkU ++ bytes "MLKEM768-P256"))
  else do
    let sid := bytes "KEM" ++ toBE 2 p256Id
    let eae := labelExtract c sid [] "eae_prk" dh
    pure (epk,expand c sid eae "shared_secret" (epk ++ pkU) 32))
  let tag := (c.hmac info (enc ++ (c.sha256 dhPk).take 4)).take 4
  let (key,nonce) := keyNonce c (if hybrid then tagPqId else p256Id) ss info
  return ⟨name,[b64 tag,b64 enc],c.aeadEnc key nonce fk⟩

end Age.Hybrid
