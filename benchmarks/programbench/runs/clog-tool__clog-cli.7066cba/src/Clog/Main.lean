import Clog.Types
import Clog.Cli
import Clog.Config
import Clog.Render
import Clog.Effects
import Clog.History
namespace Clog.Main
open Clog.Types Clog.Cli Clog.Config Clog.Render Clog.Effects Clog.History

def respond (r : Response) : Script UInt32 :=
  letI := scriptMonad
  do
    if !r.stdout.isEmpty then
      let _ ← call (.writeFd 1 r.stdout)
    if !r.stderr.isEmpty then
      let _ ← call (.writeFd 2 r.stderr)
    return r.code

def panicPaths (dir : Bool) : Script UInt32 :=
  letI := scriptMonad
  do
    let pid : Nat ← call .pid
    let loc := if dir then "690:44" else "709:38"
    return ← respond { code := 101, stderr := "\nthread 'main' (" ++ toString pid ++
      ") panicked at /usr/local/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/clog-0.11.0/src/clog.rs:" ++
      loc ++ ":\ncalled `Option::unwrap()` on a `None` value\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" }

def produce (raw cfg : Opts) (startNs : Nat) : Script UInt32 :=
  letI := scriptMonad
  do
    if cfg.latestTag && (cfg.gitDir.isSome != cfg.workTree.isSome) then
      return ← panicPaths cfg.gitDir.isSome
    let ver ← version raw
    let .ok (v, isPatch) := ver | return ← respond badVersion
    let entries ← commits raw cfg
    let now ← call (.clock true)
    let opts : Opts := { raw with sections := cfg.sections, setversion := v, patch := isPatch }
    let content := render opts (v.getD "") (isoDate now) entries
    let out := raw.changelog <|> raw.outfile <|> cfg.changelog <|> cfg.outfile
    let src := raw.changelog <|> raw.infile <|> cfg.changelog <|> cfg.infile <|> out
    let combined ← match src with
      | none => pure content
      | some file => do
        let old ← call (.read file)
        pure (content ++ "\n\n\n" ++ old.getD "")
    let ok ← match out with
      | none => call (.writeFd 1 combined)
      | some file => call (.writeFile file combined)
    if !ok then return ← respond ioError
    let finish : Nat ← call (.clock false)
    let time := (finish - startNs) / 1000000
    return ← respond { stdout := "changelog written. (took " ++ toString time ++ " ms)\n" }

def program : Script UInt32 :=
  letI := scriptMonad
  do
    let args ← call .args
    match parse args with
    | .error r => return ← respond r
    | .ok raw =>
      let start ← call (.clock false)
      let path := if raw.gitDir.isSome && raw.workTree.isSome then ".clog.toml" else raw.config.getD ".clog.toml"
      let some data ← call (.read path) | return ← respond ioError
      match applyConfig {} data with
      | .error r => return ← respond r
      | .ok cfg => return ← produce raw cfg start

def app := machine program

end Clog.Main
