import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import JsV.Types
import JsV.Cli
import JsV.Driver
import JsV.Reference
import JsV.Validate
import JsV.Output
import JsV.Engine
import JsV.Parse
namespace JsV.Main
open LojitaCtx.Posix JsV.Types JsV.Reference JsV.Validate JsV.Driver JsV.Cli

structure Context where
  opt : Options
  base : String
  sch : J
  d : Nat
  schemaOnly : Bool
  fallback : Bool
  actualDraft : Nat
  custom : Option (String × J) := none
  customDocs : Table := []

inductive Phase where
  | args (argv : List String) (cwd : String)
  | finished (code : UInt32)
  | message (msg : String) (code : UInt32)
  | parsed (o : Options) (cwd : String) (sch : J)
  | prepared (opt : Options) (base : String) (sch : J) (schemaOnly fallback : Bool)
  | metaFetch (c : Context) (m : J) (idx : Index)
  | schemaTest (c : Context)
  | cert (c : Context)
  | fetch (c : Context) (idx : Index)
  | compiled (c : Context) (idx : Index)
  | instances (c : Context) (idx : Index) (paths : List String) (ok : Bool)
  | instanceVal (c : Context) (idx : Index) (path : String) (v : J) (rest : List String) (ok : Bool)

def failMsg (s : String) : Phase := .message ("Error: " ++ s ++ "\n") 1
def schemaMsg (o : Options) (s : String) : Phase :=
  if o.output == "text" then .message ("Schema is invalid. Error: " ++ s ++ "\n") 1 else failMsg s
def rejected (c : Context) (s : String) : Phase :=
  if !c.schemaOnly && c.opt.output != "text" then .prepared c.opt c.base c.sch true true
  else schemaMsg c.opt s
def parseDoc (res : Except String Bytes) := res.bind JsV.Parse.parseBytes

def metaOf (c : Context) (d : Nat) : Node :=
  match c.custom with
  | none => metaNode d c.sch
  | some (_,s) => JsV.Engine.evaluate applyK {draft := d, formats := d ≤ 7} c.customDocs s c.sch ""

def resourceFailure (uri why : String) := "Resource '" ++ uri ++ "' is not present in a registry and retrieving it failed: " ++ why
def millis (s : Option String) (fallback : Nat) : Nat := Id.run do
  let some t := s | return fallback
  let (mant,ex) := splitFirst (t.toLower.replace "+" "") "e"
  let exp := ex.toInt?.getD 0
  let (w,f) := splitFirst mant "."
  let n := ((w ++ f).toNat?).getD 0
  let e : Int := exp + 3 - Int.ofNat f.length
  if e ≥ 0 then return min 2147483647 (n*10^(min 12 e.toNat))
  else return n / 10^(min (f.length+w.length+1) e.natAbs)
def retrieve (o : Options) (uri : String) (k : Except String J → Phase) : Action Phase :=
  let uri := if hasScheme uri then normAbsolute uri else uri
  if uri.startsWith "file:" then
    .file (fileUriPath uri) (fun res => k (parseDoc res))
  else if uri.startsWith "https://" || uri.startsWith "http://" then
    let q : HttpSpec := { uri, timeout := millis o.timeout 30000, connectTimeout := millis o.connectTimeout 10000, insecure := o.insecure, cacert := o.cacert }
    .http q (fun res => k (res.bind (fun bs => (JsV.Parse.parseBytes bs).mapError (fun _ => httpDecodeErr q))))
  else .next (k (.error ("Unknown scheme " ++ (if hasScheme uri then (splitFirst uri ":").1 else "json-schema"))))

-- Fold PEM sections without treating non-PEM preamble and comments as certs.
def derPart (tag : UInt8) (bs : Bytes) : Option (Bytes × Bytes) := do
  let t::l::data := bs | none
  guard (t == tag)
  let octets := l.toNat - 128
  let (sz,body) ← if l < 128 then pure (l.toNat,data) else do
    guard (octets > 0 && octets ≤ 8 && octets ≤ data.length)
    let n := (data.take octets).foldl (fun i b => i*256+b.toNat) 0
    pure (n,data.drop octets)
  guard (sz ≤ body.length)
  return (body.take sz,body.drop sz)

def certificateShape (bs : Bytes) : Bool := (Option.isSome <| do
  let (cert,[]) ← derPart 48 bs | none
  let (tbs,afterTbs) ← derPart 48 cert
  let (alg,signature) ← derPart 48 afterTbs
  let (bits,[]) ← derPart 3 signature | none
  guard (!tbs.isEmpty && alg.head? == some 6 && bits.length > 1)
  return ())

def certificates (bs : Bytes) : Option Bool := do
  let lines := (String.ofList (bs.map (Char.ofNat ∘ UInt8.toNat))).splitOn "\n"
  let mut reading : Option String := none
  let mut found := false
  let mut payload := []
  for line in lines do
    let line := line.trimAsciiEnd.toString
    match reading with
    | none =>
      if line.startsWith "-----BEGIN " then
        guard (line.endsWith "-----")
        reading := some (((line.drop 11).dropEnd 5).toString)
        payload := []
    | some label =>
      if line == "-----END " ++ label ++ "-----" then
        if label == "CERTIFICATE" then
          let cert ← decode64 ((String.join payload.reverse).toList.filter (fun c => !c.isWhitespace))
          guard (certificateShape cert)
          found := true
        reading := none
      else if label == "CERTIFICATE" then payload := line :: payload
  guard reading.isNone
  return found

def stepApp : Phase → Action Phase
  | .args argv cwd =>
    match parseArgs argv with
    | .error e => if e.stderr.isEmpty then .diagnostic 1 e.stdout (colorize e.stdout) (.finished e.code)
      else .diagnostic 2 e.stderr (colorize e.stderr) (.finished e.code)
    | .ok o => .file o.schema fun res =>
        match parseDoc res with
        | .error e => failMsg e
        | .ok sch => .parsed o cwd sch
  | .parsed o cwd sch => .canonicalPath cwd o.schema fun path => .prepared o (pathURI cwd path) sch o.instances.isEmpty false
  | .finished rc => .halt rc
  | .message m rc => .print 1 m (.finished rc)
  | .prepared o base s only fallback =>
    let u := (s.get "$schema").asStr
    let unknown := "Unknown meta-schema: '" ++ u ++ "'. Custom meta-schemas must be registered in the registry before use"
    let d? := draftFor s
    let build := fun (d : Nat) (custom : Option (String × J)) =>
      let c := Context.mk o base s (if only then d else o.draft.getD d) only fallback d custom []
      if only then match custom with
         | none => Phase.schemaTest c
         | some (_,m) => Phase.metaFetch c m (addDocument {docs := stock} c.d "" m)
       else Phase.cert c
    match d? with
    | some d => .next (build d none)
    | none => retrieve o (docPart u) fun
      | .ok j => build ((draftFor j).getD 2020) (some (u,j))
      | .error err => if only || o.output != "text" then schemaMsg o (resourceFailure u err) else schemaMsg o unknown
  | .metaFetch c m ix =>
    if let some e := ix.issue then .next (schemaMsg c.opt e)
    else match ix.refs.find? (fun u => !(ix.docs.lookup u).isSome) with
      | some uri => if !hasScheme uri then
          .next (schemaMsg c.opt (resourceFailure uri "No base URI is available")) else retrieve c.opt uri fun
          | .error e => schemaMsg c.opt (resourceFailure uri e)
          | .ok j => .metaFetch c m (addDocument ix c.d uri j)
      | none =>
        let failure := (checkRefsGo c.d ix.docs 512 [] "" m) <|> (regexCheck c.d (c.d ≤ 7) ix.docs 512 [] "" m)
        match failure with
        | some e => .next (schemaMsg c.opt e)
        | none => .next (.schemaTest {c with customDocs := ix.docs})
  | .schemaTest c =>
    let n := metaOf c c.actualDraft
    if n.valid then .next (.cert c)
    else .print 1 (JsV.Output.line c.opt.schema none c.opt.output c.opt.errorsOnly n) (.finished 1)
  | .cert c =>
    let idx := addDocument {docs := stock} c.d c.base c.sch
    if let some p := c.opt.cacert then
      .file p fun
        | .ok pem => match certificates pem with
          | none => failMsg "Failed to build HTTP client: builder error"
          | some true => .fetch c idx
          | some false => .fetch {c with opt := {c.opt with cacert := none}} idx
        | .error e => failMsg ("Failed to read certificate file '" ++ p ++ "': " ++ e)
    else .next (.fetch c idx)
  | .fetch c ix =>
    if let some e := ix.issue then .next (rejected c e)
    else match ix.refs.find? (fun u => !(ix.docs.lookup u).isSome) with
      | none => .next (.compiled c ix)
      | some uri => retrieve c.opt uri fun
        | .error e => rejected c (resourceFailure uri e)
        | .ok j => .fetch c (addDocument ix c.d uri j)
  | .compiled c ix => Id.run do
    if (!c.schemaOnly || c.custom.isSome) && c.sch.kind != "boolean" then
      let n := metaNode c.d c.sch
      if !n.valid then return .next (rejected c (n.msgs.headD "Invalid schema"))
    if let some e := checkRefsGo c.d ix.docs 512 [] c.base c.sch then return .next (rejected c e)
    if let some e := regexCheck c.d (c.opt.assertFormat.getD false) ix.docs 512 [] c.base c.sch then return .next (rejected c e)
    if c.schemaOnly then
      let n := metaOf c c.d
      return .print 1 (JsV.Output.line c.opt.schema none c.opt.output c.opt.errorsOnly n)
        (.finished (if c.fallback || !n.valid then 1 else 0))
    return .next (.instances c ix c.opt.instances true)
  | .instances c ix paths ok =>
    match paths with
    | [] => .halt (if ok then 0 else 1)
    | p::ps => .file p fun res =>
      match parseDoc res with
      | .error e => failMsg e
      | .ok v => .instanceVal c ix p v ps ok
  | .instanceVal c ix p v ps ok =>
    let cfg := Cfg.mk c.d (c.opt.assertFormat.getD false)
    let n := JsV.Engine.evaluate applyK cfg ix.docs c.sch v c.base
    .print 1 (JsV.Output.line c.opt.schema (some p) c.opt.output c.opt.errorsOnly n)
      (.instances c ix ps (ok && n.valid))

def app := (PosixMachine.ofFree initialArgs).bind fun (argv,cwd) =>
  drive (.args argv cwd) stepApp

end JsV.Main
