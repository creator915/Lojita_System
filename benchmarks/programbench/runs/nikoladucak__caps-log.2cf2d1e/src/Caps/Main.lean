import Caps.Types
import Caps.Runtime
import Caps.Start
import Caps.Store
import Caps.Crypto
import Caps.Dates
import Caps.Valid
import Caps.Git
import Caps.UI
import Caps.Front
import Caps.Render
import Caps.Term
import Caps.Editor
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
namespace Caps.Main
open Caps.Types Caps.Runtime LojitaCtx.Posix

def screen := Caps.Front.display
def services := Caps.Front.services fun o path hdr =>
  Caps.Editor.openFile o path hdr (Caps.Crypto.encrypt o.password) (Caps.Crypto.decrypt o.password)

inductive Phase where
  | boot
  | view (screen : Caps.UI.Screen Caps.Render.State)

def run : Phase → M (Phase ⊕ UInt32)
  | .boot => do
    let env ← Caps.Term.environment
    if let some keyFile := lookup env "CAPS_LOG_SSH_IDENTITY" then
      let argv0 ← call (.getAttr .argv0) hEnv
      if let .ok name := argv0 then
        if (str name).startsWith "/proc/" && lookup env "GIT_SSH" == some (str name) then
          return .inr (← Caps.Git.sshMode keyFile)
    let some (o,raw) ← Caps.Start.loadOptions | return .inr 0
    if o.encrypt || o.decrypt then
      let codec := if o.encrypt then Caps.Crypto.encrypt o.password else Caps.Crypto.decrypt o.password
      Caps.Store.applyCrypto o (fun s => (Caps.Dates.parse o.fmt s).isSome) codec (Caps.Crypto.marker o.password)
      return .inr 0
    Caps.Start.unlessError (← free (Caps.Valid.normalOnly o (some raw)))
    let marked ← Caps.Store.prepareHome o
    if !o.password.isEmpty then
      if !marked then throw "Password provided for a non encrypted repository!"
      Caps.Store.checkPassword o (Caps.Crypto.valid o.password)
    let remote ← Caps.Start.checked (Caps.Valid.gitOptions o (some raw))
    let c ← Caps.UI.launch screen services o (marked && o.password.isEmpty) remote
    return .inl (.view c)
  | .view c => do
    match ← Caps.UI.tick screen services c with
    | .inr n => return .inr n
    | .inl next => return .inl (.view next)

def app := drive Phase.boot run

end Caps.Main
