import Surgeon.Types
import Surgeon.PluginJson
import Surgeon.PluginRegistry
import Surgeon.PluginHttp
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Io.FsLib
namespace Surgeon.Plugins
open Surgeon.Types Surgeon.PluginRegistry LojitaCtx.Posix LojitaCtx.Io

private abbrev A := Surgeon.Types.Answer
private def out (s : String) (rc : UInt32 := 0) : A := {stdout := s, status := rc}
private def err (s : String) : A := {stderr := s, status := 1}

private def missing (path : String) := "Failed to open plugins.json file. PLUGIN_PATH: " ++ path ++ "\n"
private def corrupt (path : String) := "Failed to parse plugins.json file. PLUGIN_PATH: " ++ path ++ "\n"
private def noPlugins (path : String) := "No plugins found. Plugin File: " ++ path ++ "\n"

-- The caller prints this *once*, before dispatch. manage returns only the command's output.
def startup (path : String) (raw : Option String) : String :=
  match raw with
  | none => missing path
  | some s => if (decode s).isSome then "" else corrupt path

-- A flag is its long option name, without the two CLI hyphens. No file/network access.
def rules (raw : Option String) : List (String × String × String) :=
  match raw.bind decode with
  | none => []
  | some r => r.allRules.map fun x => (x.flag,x.label,x.regex)

private def shown (s : String) :=
  String.ofList ((s.toList.take 2048).map fun c => if c.toNat < 32 || (127 ≤ c.toNat && c.toNat < 160) then '?' else c)

private def noSource (s : String) := "[-] Error: No existing plugin found with the given URL: " ++ shown s ++ "\n"

private def statusText (n : Nat) : String :=
  let phrase := match n with
    | 301 => " Moved Permanently" | 302 => " Found" | 304 => " Not Modified"
    | 307 => " Temporary Redirect" | 308 => " Permanent Redirect" | 400 => " Bad Request"
    | 401 => " Unauthorized" | 403 => " Forbidden" | 404 => " Not Found"
    | 405 => " Method Not Allowed" | 410 => " Gone" | 429 => " Too Many Requests"
    | 500 => " Internal Server Error" | 502 => " Bad Gateway" | 503 => " Service Unavailable"
    | 504 => " Gateway Timeout" | _ => ""
  toString n ++ phrase

private def fetchFailure : PluginHttp.Failure → A
  | .http code => out ("Error: Received a " ++ statusText code ++ " status code from the server.\n") 1
  | .reason why => err ("[-] Error: Failed to parse plugins.json from the provided URL. Reason: " ++ why ++ "\n")

inductive Change where
  | add
  | update

structure Pending where
  change : Change
  source : String
  target : PluginHttp.Target
  later : List String
  staged : Option Registry

-- Pure transition boundary. In particular, no write is emitted for a failed batch.
inductive Plan where
  | answer (value : A)
  | write (data : Bytes) (onSuccess : A)
  | download (job : Pending)

private def commit (r : Registry) (message : String) : Plan :=
  if !distinctRules r.allRules then .answer (err "[-] Error: Too many rules or duplicate plugin flag.\n")
  else
    let s := r.encode
    if s.utf8ByteSize > registryLimit then .answer (err "[-] Error: Plugin registry exceeds byte limit.\n")
    else .write s.toUTF8.data.toList (out message)

private def request (how : Change) (r : Option Registry) (source : String) (tail : List String) : Plan :=
  match PluginHttp.prepare source with
  | .ok u => .download ⟨how,sourceKey source,u,tail,r⟩
  | .error e => .answer (fetchFailure e)

private def listRequested (c : Config) : Bool :=
  c.on "list"

def beginPlan (c : Config) (path : String) (raw : Option String) : Plan := Id.run do
  let r? := raw.bind decode
  if raw.isSome && r?.isNone then return .answer (out (corrupt path) 1)
  if listRequested c then
    match r? with
    | none => return .answer (out (missing path ++ noPlugins path) 1)
    | some r => return .answer (if r.entries.isEmpty then out (noPlugins path) 1 else out r.listText)
  if !c.add.isEmpty then
    if r?.any (fun r => r.sources.contains (sourceKey c.add)) then
      return .answer (out ("[-] Error: Plugin already installed: " ++ shown c.add ++ "\n") 1)
    return request .add r? c.add []
  if !c.remove.isEmpty then
    let some r := r? | return .answer (out (missing path) 1)
    let some reduced := r.remove c.remove | return .answer (out (noSource c.remove) 1)
    return commit reduced ("Removed plugin: " ++ shown c.remove ++ "\n")
  let all := c.update == "all"
  let some r := r? | return .answer (out (missing path ++ (if all then "" else noSource c.update)) 1)
  if !all then
    let key := sourceKey c.update
    if !r.sources.contains key then return .answer (out (noSource c.update) 1)
    return request .update r? key []
  let first :: tail := r.sources | return .answer (out (noPlugins path) 1)
  if tail.length ≥ 32 then return .answer (err "[-] Error: More than 32 plugin URLs; update by URL.\n")
  return request .update r? first tail

def received (path : String) (job : Pending) (reply : PluginHttp.Reply) : Plan := Id.run do
  let .ok text := reply | return .answer (match reply with
    | .error e => fetchFailure e | .ok _ => err "[-] Error: HTTP transfer failed.\n")
  let some doc := PluginJson.parse PluginHttp.responseLimit text
    | return .answer (fetchFailure (.reason "invalid plugins.json response"))
  let some r := job.staged
    | return .answer (out (missing path ++ "[-] Error: Failed to open plugins.json file.\n") 1)
  let some fresh := package job.source doc
    | return .answer (fetchFailure (.reason "expected declarative regex rules with unique flag names"))
  let revised := r.install fresh
  match job.later with
  | next :: tail => return request .update (some revised) next tail
  | [] => return commit revised (match job.change with
    | .add => "Added plugin: " ++ job.source ++ "\n" | .update => "Updated plugins.\n")

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)

inductive State where
  | ready (p : Plan)
  | saving (data : Bytes) (onSuccess : A) (writer : FsLib.AtomicState)
  | reading (job : Pending) (reader : PluginHttp.State)

def manage (c : Config) (path : String) (raw : Option String) : PosixMachine CoreCaps State Surgeon.Types.Answer :=
  let save := fun data => FsLib.writeFileAtomic hIo hFs path.toUTF8.data.toList data 0o600
  ⟨.ready (beginPlan c path raw), fun
    | .ready (.answer a) => pure (.inr a)
    | .ready (.write data ok) =>
      if path.isEmpty || path.toList.any (fun ch => ch.toNat == 0) then
        pure (.inr (err "[-] Error: Invalid plugin registry path.\n"))
      else pure (.inl (.saving data ok (save data).init))
    | .ready (.download job) => pure (.inl (.reading job (PluginHttp.fetch job.target).init))
    | .saving data ok s => do
      match ← (save data).step s with
      | .inl next => return .inl (.saving data ok next)
      | .inr (.ok ()) => return .inr ok
      | .inr _ => return .inr (err "[-] Error: Failed to write plugins.json file.\n")
    | .reading job s => do
      match ← (PluginHttp.fetch job.target).step s with
      | .inl next => return .inl (.reading job next)
      | .inr result => return .inl (.ready (received path job result))⟩

end Surgeon.Plugins
