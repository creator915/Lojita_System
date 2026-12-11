import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Frontend.Protocol
import LojitaSys.Frontend.Store
import LojitaSys.Frontend.Backend
import LojitaSys.Frontend.Server
namespace LojitaSys.Frontend.WebMain

open LojitaCtx.Posix LojitaCtx.Oracle LojitaSys.Chassis.JsonRpc
open LojitaSys.Frontend.Protocol LojitaSys.Frontend.Store
open LojitaSys.Frontend.Backend LojitaSys.Frontend.Server

def fallbackHash := "fc2c18f1a073aa08fc0d33fe5ccfe14f0f3ab4682ad2969c070ff3a9126017da"

def usage := "Usage: lojita-web [--help | --version] [--port N] [--workspace PATH] [--nodes-root PATH] [--closure HASH] [--orch-bin PATH] [--kernel-sock PATH]\nDefault: http://127.0.0.1:8787/ · stop with Ctrl+C\n"

private def flags (seen : Fields) : List String → Except String Fields
  | [] => .ok seen
  | [k] => .error ("missing argument for " ++ k)
  | k :: v :: rest =>
    if !["--port","--workspace","--nodes-root","--closure","--orch-bin","--kernel-sock"].contains k then
      .error ("unknown option: " ++ k)
    else if v.isEmpty || (field? seen k).isSome then .error ("empty or repeated option: " ++ k)
    else flags ((k,v)::seen) rest

private def absolutePath (cwd s : String) : String :=
  let path := if s.startsWith "/" then s else pathJoin cwd s
  let parts := (path.splitOn "/").foldl (fun (acc : List String) x =>
    if x == "" || x == "." then acc else if x == ".." then acc.drop 1 else x :: acc) []
  "/" ++ String.intercalate "/" parts.reverse

private def uniqueSetting (env : List (Bytes × Bytes)) (key : String) : Except String (Option Bytes) :=
  match env.filter (fun kv => kv.1 == utf8Bytes key) with
  | [] => .ok none
  | [(_,v)] => .ok (some v)
  | _ => .error ("ambiguous inherited setting: " ++ key)

-- Capture an existing node's delegation identity before cleaning the exec environment.
-- The parent closure is never taken from --closure or from a browser request.
def wakeEnvironment (env : List (Bytes × Bytes)) (ws sock : String) : Except String WakeEnvironment := do
  let role ← uniqueSetting env "LOJITA_ROLE"
  let hash ← uniqueSetting env "LOJITA_CLOSURE_HASH"
  let node ← uniqueSetting env "LOJITA_NODE_DIR"
  let parent : Option ParentIdentity ← match role with
    | none =>
      if node.isSome then throw "incomplete node identity: missing parent role"
      else pure none
    | some rb => do
      let r := bytesToString rb
      let h := bytesToString (hash.getD [])
      if (slug? r).isNone || !validHash h then throw "incomplete or invalid parent role/closure"
      pure (some ⟨r,h⟩)
  let reserved := ["LOJITA_WORKSPACE","LOJITA_KERNEL_SOCK","LOJITA_ROLE","LOJITA_CLOSURE_HASH","LOJITA_NODE_DIR"].map utf8Bytes
  let overrides := [(utf8Bytes "LOJITA_WORKSPACE",utf8Bytes ws),(utf8Bytes "LOJITA_KERNEL_SOCK",utf8Bytes sock)]
  return ⟨overrides ++ env.filter (fun kv => !reserved.contains kv.1),parent⟩

private def installedDefault (ws : String) : X String := do
  let r ← liftM (readAt none (utf8Bytes (pathJoin ws ".lojita/ui-dogfood.closure")) 4096).run
  match r with
  | .ok bs => return bytesToString (trimBytes bs)
  | .error (404,_) => return fallbackHash
  | .error e => throw e

private def configure (f : Fields) : X Config := do
  let env : List (Bytes × Bytes) ← need "environment" (FreeSys.call (PolyOp.getAttr .environ).toSys hEnv)
  let os := fun key => ((env.find? (fun kv => kv.1 == utf8Bytes key)).map (bytesToString ·.2)).filter (!·.isEmpty)
  let cwd := bytesToString (← need "getcwd" (FreeSys.call (PolyOp.getAttr .cwd).toSys hFs))
  let arg := fun k d => (field? f k).getD d
  let some port := (arg "--port" "8787").toNat? | throw (400,"expected a decimal port")
  if port == 0 || port >= 65536 then throw (400,"expected port 1..65535")
  let inheritedWs := absolutePath cwd ((os "LOJITA_WORKSPACE").getD cwd)
  let ws := absolutePath cwd (arg "--workspace" inheritedWs)
  let root := absolutePath cwd (arg "--nodes-root" (pathJoin ws ".lojita/web-nodes"))
  let kernel := absolutePath cwd (arg "--kernel-sock" (pathJoin ws ".lojita/kerneld.sock"))
  let orch := absolutePath cwd (arg "--orch-bin" (pathJoin ws ".lojita/lojita-sys-orch"))
  let hash ← match (field? f "--closure").orElse (fun _ => os "LOJITA_CLOSURE_HASH") with
    | some h => pure h
    | none => installedDefault ws
  if !validHash hash then throw (400,"expected a 64-digit lowercase closure hash")
  let childEnv ← match wakeEnvironment env ws kernel with
    | .ok e => pure e
    | .error m => throw (403,m)
  if childEnv.parent.isSome && ws != inheritedWs then
    throw (403,"a node-scoped launch must use its parent workspace")
  let roles ← liftM (installedRoles ws hash)
  return ⟨port,ws,root,hash,orch,kernel,roles,childEnv⟩

private def note (fd : Fd) (msg : String) : Act Unit := do
  let _ ← FreeSys.call (PolyOp.mutate (.stream fd msg.toUTF8 none)).toSys hIo
  return ()

private def setup : X (Option (Config × Fd × Fd)) := do
  let args : List Bytes ← need "arguments" (FreeSys.call (PolyOp.getAttr .args).toSys hEnv)
  if args == [utf8Bytes "--help"] || args == [utf8Bytes "-h"] then
    liftM (note 1 usage)
    return none
  if args == [utf8Bytes "--version"] then
    let exe ← need "executable name" (FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv)
    let st : Ret StatObs ← liftM (FreeSys.call (PolyOp.getAttr (.stat (.atPath none exe true))).toSys hFs : Act (Ret StatObs))
    let size := match st with | .ok s => " · " ++ toString s.size ++ " bytes" | _ => ""
    liftM (note 1 ("lojita-web 1 · Lojita POSIX" ++ size ++ "\n"))
    return none
  let f ← match flags [] (args.map bytesToString) with
    | .ok v => pure v
    | .error m => throw (400,m ++ "\n" ++ usage)
  let cfg ← configure f
  let root ← rootFd cfg.nodesRoot
  let result ← liftM ((do
    need "lock nodes root (one supervisor per root)"
      (FreeSys.call (PolyOp.setAttr (.flock root true false true)).toSys hFs)
    listener cfg.port : X Fd).run)
  match result with
  | .error e => liftM (close root); throw e
  | .ok lfd =>
    liftM (note 2 ("Lojita workbench · http://127.0.0.1:" ++ toString cfg.port ++ "/\n"))
    return some (cfg,root,lfd)

def app :=
  (PosixMachine.ofFree (do
    match ← setup.run with
    | .ok v => return Sum.inr v
    | .error (c,m) =>
      note 2 ("lojita-web: " ++ m ++ "\n")
      return Sum.inl (if c == 400 then (2 : UInt32) else 1) : Act _)).bind fun
      | .inl rc => PosixMachine.doneOr (.inl rc)
      | .inr none => PosixMachine.doneOr (.inl (0 : UInt32))
      | .inr (some (cfg,root,lfd)) => PosixMachine.doneOr (.inr (serve cfg root lfd))

end LojitaSys.Frontend.WebMain
