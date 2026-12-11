import Age.Types
import Age.Native
import Age.Stream
import Age.Runtime
import Age.Plugin
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
namespace Age.Driver

open Age.Types Age.Runtime LojitaCtx.Posix

structure Services where
  cli : String → List String → Except Notice Options
  recipient : String → Except String Recipient
  recipients : String → Data → String × Except String (List Recipient)
  identities : String → Data → Except String (List Identity)
  filePub : Data → Except String Recipient
  sshUnlock : Data → Data → Except String Data
  pluginName : String → Bool
  pluginId : String → String
  parse : Data → Except String Parsed
  b64 : Data → String
  unb64 : String → Option Data
  c : CryptoOps
  derive : CryptoOps → Data → Data → Nat → Data
  decode : CryptoOps → Parsed → Data → Except String Data
  unwrapOther : Identity → Stanza → Except String (Option Data)
  wrapOther : Recipient → Data → Data → Except String Stanza
  recipientOther : Identity → Except String Recipient

def pathIn (o : Options) := if (o.input.getD "-").isEmpty then "-" else o.input.getD "-"
def pathOut (o : Options) := o.output.getD ""
def fdName (p : String) := if p == "-" then "/dev/stdin" else p

def directKeys (o : Options) := o.keys.filterMap fun | .recipient s => some s | _ => none
def recFiles (o : Options) := o.keys.filterMap fun | .recFile s => some s | _ => none
def idArgs (o : Options) := o.keys.filter fun | .idFile _ | .plugin _ => true | _ => false

def warnDups (xs : List String) (what : String) : Script Unit :=
  letI := scriptMonad
  do
    let mut seen := []
    let mut warned := []
    for x in xs do
      if seen.contains x && !warned.contains x then
        warned := x :: warned
        printFd 2 ("age: warning: duplicate " ++ what ++ " " ++ reprStr x ++ "\n")
      seen := x :: seen

def isInputStdin (o : Options) : Bool := pathIn o == "-"

def keyData (p : String) (isId stdinTaken : Bool) : Run Data :=
  letI := scriptMonad
  do
    let ctx := if isId then "reading " ++ reprStr p ++ ": " else "failed to parse recipient file " ++ reprStr p ++ ": "
    let openTag := if isId then "failed to open file: " else "failed to open recipient file: "
    let readTag := if isId then "failed to read " ++ reprStr p ++ ": failed to read identities file: "
                    else reprStr p ++ ": failed to read recipients file: "
    if p == "-" && stdinTaken then throw (ctx ++ "standard input is used for multiple purposes")
    let fd ← if p == "-" then pure 0 else
      result (← openFd p) (ctx ++ openTag ++ "open " ++ p ++ ": ")
    withClose fd (p != "-") do
      let d ← result (← readFd fd (if isId then 16*1024*1024+1 else 0)) (ctx ++ readTag ++ "read " ++ fdName p ++ ": ")
      if isId && d.length > 16*1024*1024 then throw (ctx ++ "identity file is too large")
      return d

structure LoadedId where
  ident : Identity
  source : Data := []

def sidecar (b : Services) (path : String) : Run Identity :=
  letI := scriptMonad
  do
    let base := "reading " ++ reprStr path ++ ": "
    let msg := base ++ "failed to obtain public key for " ++ reprStr path ++ " SSH key"
    if path == "-" then throw (msg ++ "\n\nUse a file for which the corresponding \".pub\" file exists, or convert the private key to a modern format with \"ssh-keygen -p -m RFC4716\"")
    let path' := path ++ ".pub"
    let rr ← openFd path'
    let fd ← (match rr with
      | .ok fd => pure fd
      | .err why => throw (msg ++ ": open " ++ path' ++ ": " ++ errMsg why ++ "\n\nEnsure " ++ reprStr path' ++ " exists, or convert the private key " ++ reprStr path ++ " to a modern format with \"ssh-keygen -p -m RFC4716\"")
      | _ => throw msg : Run Fd)
    let d ← withClose fd true (result (← readFd fd) (msg ++ ": read " ++ path' ++ ": "))
    let pk ← checked ((b.filePub d).mapError fun why => base ++ "failed to parse " ++ reprStr path' ++ ": " ++ why)
    match pk with
    | .sshRSA blob .. => return .encryptedSSH blob "ssh-rsa" path
    | .sshEd blob .. => return .encryptedSSH blob "ssh-ed25519" path
    | _ => throw (base ++ "unsupported SSH key")

def gather (b : Services) (o : Options) : Run (List Recipient × List LoadedId) :=
  letI := scriptMonad
  do
    let mut rs := []
    let mut ids := []
    let mut taken := isInputStdin o
    for x in directKeys o do
      rs := (← checked (b.recipient x)) :: rs
    for x in recFiles o do
      let d ← keyData x false taken
      taken := taken || x == "-"
      let (w,r) := b.recipients x d
      if !w.isEmpty then printFd 2 w
      rs := (← checked r).reverse ++ rs
    for a in idArgs o do
      match a with
      | .idFile x =>
        let d ← keyData x true taken
        taken := taken || x == "-"
        for i in (← checked (b.identities x d)) do
          match i with
          | .encryptedSSH blob _ _ =>
            let j ← if blob.isEmpty then sidecar b x else pure i
            ids := ⟨j, d⟩ :: ids
          | _ => ids := ⟨i, []⟩ :: ids
      | .plugin name =>
        if !b.pluginName name then throw ("initializing " ++ reprStr name ++ ": invalid plugin name: " ++ reprStr name)
        ids := ⟨.plugin name (b.pluginId name), []⟩ :: ids
      | _ => pure ()
    return (rs.reverse, ids.reverse)

def emptyHints := "the file is not passphrase-encrypted, identities are required\nage: hint: specify identities with -i/--identity or -j to decrypt this file"
def forbiddenScrypt := "file is passphrase-encrypted but identities were specified with -i/--identity or -j\nage: hint: remove all -i/--identity/-j flags to decrypt passphrase-encrypted files"
def promptDecrypt (b : Services) (s : Stanza) (label : String) : Run Data :=
  letI := scriptMonad
  do
    let pw ← wrapError "could not read passphrase: could not read passphrase: " (readPassword label)
    checked (Native.unwrapPass b.c b.unb64 b.derive pw s)

def unlock (b : Services) (cipher : Data) (name : String) : Run (List Identity) :=
  letI := scriptMonad
  do
    let p ← wrapError "failed to decrypt identity file: " (checked (b.parse cipher))
    let [s] := p.stanzas | throw "identity file is encrypted with age but not with a passphrase"
    if s.typ != "scrypt" then throw "identity file is encrypted with age but not with a passphrase"
    let key ← wrapError "failed to decrypt identity file: " (promptDecrypt b s ("Enter passphrase for identity file " ++ reprStr name ++ ": "))
    let data ← wrapError "failed to decrypt identity file: " (checked (b.decode b.c p key))
    let noise := "reading " ++ reprStr name ++ ": failed to read " ++ reprStr name ++ ": "
    checked ((b.identities name data).mapError fun e => if e.startsWith noise then (e.drop noise.length).toString else e)

def asRecipient (b : Services) : Identity → Except String Recipient
  | .x25519 sk => pure (.x25519 (Native.publicX b.c sk))
  | .sshRSA blob n e _ => pure (.sshRSA blob n e)
  | .sshEd blob pub _ => pure (.sshEd blob pub)
  | .plugin name key => pure (.plugin name key true)
  | other => b.recipientOther other

def keyRecipients (b : Services) (ids : List Identity) : Run (List Recipient) :=
  letI := scriptMonad
  do
    let mut rs := []
    for i in ids do
      match i with
      | .encryptedAge ct name =>
        let more ← wrapError ("internal error processing " ++ reprStr name ++ ": ") (unlock b ct name)
        for j in more do rs := (← checked (asRecipient b j)) :: rs
      | _ => rs := (← checked (asRecipient b i)) :: rs
    return rs.reverse

def tryId (b : Services) (ss : List Stanza) (i : Identity) : Run (Option Data) :=
  letI := scriptMonad
  do
    if let .plugin name val := i then
      let m := (Plugin.unwrap b.b64 b.unb64 name val ss).map (fun x => x.map fun sts => {stanzas := sts, labels := [] : Plugin.Wrapped})
      let w : Plugin.Wrapped ← ExceptT.mk (runPlugin m)
      match w.stanzas with
      | [] => return none
      | [one] => if one.body.length == 16 then return some one.body else throw "invalid file key length from plugin"
      | _ => throw "plugin returned more than one file key"
    for s in ss do
      let rs := match i with
        | .x25519 sk => Native.unwrapX b.c b.unb64 sk s
        | _ => b.unwrapOther i s
      if let some key ← checked rs then return some key
    return none

def tryLocked (b : Services) (ss : List Stanza) (blob : Data) (kind name : String) (source : Data) : Run (Option Data) :=
  letI := scriptMonad
  do
    let tag := b.b64 ((b.c.sha256 blob).take 4)
    if !(ss.any fun s => s.typ == kind && s.args.head? == some tag) then return none
    let pass ← wrapError ("failed to obtain passphrase: could not read passphrase for " ++ reprStr name ++ ": ")
      (readPassword ("Enter passphrase for " ++ reprStr name ++ ": "))
    let dec ← wrapError "failed to decrypt SSH key file: " (checked (b.sshUnlock pass source))
    let unlocked ← checked (b.identities name dec)
    for i in unlocked do
      if let some key ← tryId b ss i then return some key
    return none

def decryptKey (b : Services) (p : Parsed) (ids : List LoadedId) : Run Data :=
  letI := scriptMonad
  do
    let usePass := p.stanzas.any fun s => s.typ == "scrypt"
    if ids.isEmpty then
      if !usePass then throw emptyHints
      let [s] := p.stanzas | throw "an scrypt recipient must be the only one"
      return ← promptDecrypt b s "Enter passphrase: "
    for ent in ids do
      match ent.ident with
      | .encryptedSSH blob kind name =>
        if let some k ← tryLocked b p.stanzas blob kind name ent.source then return k
      | .encryptedAge ct nm =>
        let more ← unlock b ct nm
        for i in more do
          if let some k ← tryId b p.stanzas i then return k
      | _ =>
        if let some k ← tryId b p.stanzas ent.ident then return k
    if usePass && p.stanzas.length == 1 then throw forbiddenScrypt
    throw "no identity matched any of the recipients"

def autoPass (rng : Data) : String :=
  let consonants := #["b","c","d","f","g","h","j","k","l","m","n","p","r","s","t","v"]
  let vowels := #["a","e","i","o","u","ai","au","ea","ee","ei","eu","ie","oa","oi","oo","ou"]
  let syllable := fun x : UInt8 => consonants[x.toNat / 16]! ++ vowels[x.toNat % 16]!
  let a := rng.toArray
  String.intercalate "-" ((List.range (a.size / 2)).map fun i => syllable a[2*i]! ++ syllable a[2*i+1]!)

def choosePass : Run Data :=
  letI := scriptMonad
  do
    let pass ← wrapError "could not read passphrase: " (readPassword "Enter passphrase (leave empty to autogenerate a secure one): ")
    if pass.isEmpty then
      let passwd := autoPass (← entropy 20)
      printFd 2 ("age: using autogenerated passphrase " ++ reprStr passwd ++ "\n")
      return bytes passwd
    let pass2 ← wrapError "could not read passphrase: " (readPassword "Confirm passphrase: ")
    if pass != pass2 then throw "passphrases didn't match"
    return pass

def wrapKeys (b : Services) (rs : List Recipient) (fk : Data) : Run (List Stanza) :=
  letI := scriptMonad
  do
    let mut stanzas := []
    let mut i := 0
    let mut labels : Option (List String) := none
    for r in rs do
      let bundle ← wrapError ("failed to wrap key for recipient #" ++ toString i ++ ": ") (do
        match r with
        | .plugin n val byId =>
          ExceptT.mk (runPlugin (Plugin.wrapLabeled b.b64 b.unb64 n val byId fk))
        | _ =>
          let rand ← entropy 160
          let pq := match r with | .pq _ | .tag true _ => true | _ => false
          let st ← checked (match r with
            | .x25519 pub => Native.wrapX b.c b.b64 pub fk (rand.take 32)
            | _ => b.wrapOther r fk rand)
          pure {stanzas := [st], labels := if pq then ["postquantum"] else [] : Plugin.Wrapped})
      if let some old := labels then
        if !Plugin.sameLabels old bundle.labels then
          if old.contains "postquantum" != bundle.labels.contains "postquantum" then
            throw "incompatible recipients: can't mix post-quantum and classic recipients, or the file would be vulnerable to quantum computers"
          throw "incompatible recipients"
      labels := some bundle.labels
      stanzas := bundle.stanzas.reverse ++ stanzas
      i := i+1
    return stanzas.reverse

def openOutput (p : String) (enc : Bool) : Run Fd :=
  letI := scriptMonad
  do
    if p.isEmpty || p == "-" then return 1
    result (← openFd p {access := .writeOnly,create := true,trunc := true} 0o666)
      ((if enc then "failed to write header: " else "") ++ "open " ++ p ++ ": ")

def absolutePath (cwd p : String) : String := Id.run do
  let path := if p.startsWith "/" then p else cwd ++ "/" ++ p
  let mut rev := []
  for seg in path.splitOn "/" do
    if seg == ".." then rev := rev.drop 1
    else if seg != "" && seg != "." then rev := seg :: rev
  return "/" ++ String.intercalate "/" rev.reverse

def runFile (b : Services) (o : Options) : Run Unit :=
  letI := scriptMonad
  do
    warnDups (directKeys o) "recipient"
    warnDups (recFiles o) "recipients file"
    warnDups ((idArgs o).filterMap fun | .idFile p => some p | _ => none) "identity file"
    let i := pathIn o
    let out := pathOut o
    let stdinp := isInputStdin o
    let fd ← if stdinp then pure 0 else result (← openFd i) ("failed to open input file " ++ reprStr i ++ ": open " ++ i ++ ": ")
    withClose fd (!stdinp) do
      if !out.isEmpty && out != "-" then
        let paths := (if stdinp then [] else [i]) ++ recFiles o ++ ((idArgs o).filterMap fun | .idFile x => some x | _ => none)
        let .ok cwd ← perform (.getAttr .cwd) hFs | throw "failed to get current directory"
        let abs := absolutePath (str cwd) out
        if paths.any (fun path => path != "-" && absolutePath (str cwd) path == abs) then throw ("input and output file are the same: " ++ reprStr out)
      if !out.isEmpty && out != "-" && !stdinp then
        let r1 : Ret StatObs ← perform (.getAttr (.stat (.fd fd))) hIo
        let r2 : Ret StatObs ← perform (.getAttr (.stat (.atPath none (bytes out) true))) hFs
        if let .ok s1 := r1 then
          if let .ok s2 := r2 then
            if s1.ino == s2.ino && s1.dev == s2.dev then throw ("input and output file are the same: " ++ reprStr out)
      if !o.decrypt && !o.armor && out.isEmpty && (← isTTY 1) then
        throw "refusing to output binary to the terminal\nage: hint: did you mean to use -a/--armor?\nage: hint: force anyway with \"-o -\""
      let (rs,ids) ← gather b o
      if o.decrypt then
        let .header p cursor ← runStream (Age.Stream.readHeader fd (fdName i))
          | throw "failed to read header"
        let fk ← decryptKey b p ids
        let _ ← runStream (Age.Stream.decrypt b.c p cursor fk fd (fdName i) out)
        pure ()
      else
        let fileKey ← entropy 16
        let sts ← if o.passphrase then do
          let pw ← choosePass
          pure [Native.wrapPass b.c b.b64 b.derive pw fileKey (← entropy 16)]
        else do
          let all := rs ++ (← keyRecipients b (ids.map LoadedId.ident))
          wrapKeys b all fileKey
        let nonce ← entropy 16
        let dst ← openOutput out true
        withClose dst (out != "" && out != "-") do
          let _ ← runStream (Age.Stream.encrypt b.c sts fileKey nonce o.armor fd dst (fdName i)
            (if out == "-" || out == "" then "/dev/stdout" else out))
          pure ()

def start (b : Services) : Script UInt32 :=
  letI := scriptMonad
  do
    let .ok args ← perform (.getAttr .args) hEnv | return 1
    let .ok cmd ← perform (.getAttr .argv0) hEnv | return 1
    match b.cli (str cmd) (args.map str) with
    | .error n =>
      printFd 1 n.stdout
      printFd 2 n.stderr
      return n.code
    | .ok o =>
      match ← (runFile b o).run with
      | .ok () => return 0
      | .error why =>
        printFd 2 (errorText why)
        return 1

end Age.Driver
