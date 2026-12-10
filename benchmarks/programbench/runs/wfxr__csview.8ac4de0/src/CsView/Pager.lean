import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp

namespace CsView.Pager
open LojitaCtx.Posix

private def hIo   : .fdIoCap   ∈ CoreCaps := .head _
private def hFs   : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hTty  : .ttyCap    ∈ CoreCaps := .tail _ (.tail _ (.head _))
private def hEnv  : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hProc : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def bytes (s : String) : Bytes := s.toUTF8.data.toList

private def envValue (env : List (Bytes × Bytes)) (key : String) : Option Bytes :=
  let k := bytes key
  (env.find? (fun kv => kv.1 == k)).map Prod.snd

-- Direct argv syntax, not a shell language. ASCII whitespace separates words;
-- quotes group bytes; backslash quotes the next byte outside of single quotes.
-- Empty quoted arguments survive. Nothing is expanded or evaluated.
private def splitArgs (raw : Bytes) : Option (List Bytes) := go raw none false [] [] where
  push (active : Bool) (word : Bytes) (words : List Bytes) :=
    if active then word.reverse :: words else words
  go : Bytes → Option UInt8 → Bool → Bytes → List Bytes → Option (List Bytes)
    | [], quote, active, word, words =>
      if quote.isSome then none else some (push active word words).reverse
    | c :: cs, quote, active, word, words =>
      if c == 0 then none
      else if quote == some c then go cs none true word words
      else if c == 92 && quote != some 39 then
        match cs with
        | [] => none
        | x :: xs => if x == 0 then none else go xs quote true (x :: word) words
      else if quote.isNone && (c == 39 || c == 34) then go cs (some c) true word words
      else if quote.isNone && (c == 32 || (9 ≤ c && c ≤ 13)) then
        go cs none false [] (push active word words)
      else go cs quote true (c :: word) words

private def pagerArgs (env : List (Bytes × Bytes)) : Option (List Bytes) :=
  match envValue env "CSVIEW_PAGER" <|> envValue env "PAGER" with
  | some raw => splitArgs raw
  | none => some [bytes "less", bytes "-FRSX"]

private def pathDirs (path : Bytes) : List Bytes := go path [] [] where
  go : Bytes → Bytes → List Bytes → List Bytes
    | [], dir, dirs => (dir.reverse :: dirs).reverse
    | c :: cs, dir, dirs =>
      if c == 58 then go cs [] (dir.reverse :: dirs) else go cs (c :: dir) dirs

private def candidates (env : List (Bytes × Bytes)) (name : Bytes) : List Bytes :=
  if name.contains 47 then [name]
  else
    let path := (envValue env "PATH").getD (bytes "/usr/bin:/bin")
    if path.contains 0 then [] else
      (pathDirs path).map fun dir =>
        if dir.isEmpty then bytes "./" ++ name
        else if dir.getLast? == some 47 then dir ++ name
        else dir ++ (47 :: name)

-- X_OK alone accepts searchable directories. Check for a regular file,
-- following symlinks, and use effective IDs for the execute-permission check.
private def probe (path : Bytes) : FreeSys CoreCaps (Ret Bool) := do
  let st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none path true))).toSys hFs
  match st with
  | .ok { kind := .regular, .. } =>
    let access ← FreeSys.call (PolyOp.getAttr (.access none path 1 true)).toSys hFs
    return access.map (fun _ => true)
  | _ => return st.map (fun _ => false)

private def findProgram : List Bytes → FreeSys CoreCaps (Option Bytes)
  | [] => pure none
  | path :: rest => do
    match ← probe path with
    | .ok true => return some path
    | .ok false | .err .ENOENT | .err .ENOTDIR | .err .EACCES => findProgram rest
    | _ => return none

private def closeFd (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

/-- Return none to keep writing to fd 1, without ever replacing parent stdout.
    Otherwise write to the returned writer and pass the pair to finishOutput.
    An explicitly empty or malformed pager setting requests the stdout fallback. -/
def openOutput (disabled : Bool) : FreeSys CoreCaps (Option (Fd × Fd)) := do
  if disabled then return none
  let .ok true ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty | return none
  let .ok env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv | return none
  let some (name :: args) := pagerArgs env | return none
  if name.isEmpty then return none
  let some exe ← findProgram (candidates env name) | return none
  let .ok (rd, wr) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo | return none

  -- If stdin was closed, rd can be 0. Don't rely on dup2(0,0) clearing CLOEXEC.
  let inputRes ← if rd == 0 then do
      let dup ← FreeSys.call (PolyOp.acquire (.dupFrom rd 3 true)).toSys hIo
      closeFd rd
      pure dup
    else pure (.ok rd)
  let .ok input := inputRes | closeFd wr; return none
  -- If stderr was closed, fd 2 may now be a pipe end. In particular, never
  -- pass the writer to the child as stderr: it would keep its own input alive.
  let stderrMap : List (Fd × Fd) := if rd == 2 || wr == 2 then [] else [(2, 2)]
  let spec : SpawnSpec := {
    program := exe
    argv := name :: args
    fdMap := (input, 0) :: (1, 1) :: stderrMap
    newProcessGroup := false
  }
  let child ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  closeFd input
  match child with
  | .ok cfd => return some (wr, cfd)
  | _ => closeFd wr; return none

-- Request a blocking reap. Bound retries for transient replies so even a model
-- that reports interruption forever still reaches the final descriptor close.
private def reap (child : Fd) (retries : Nat) : FreeSys CoreCaps Unit := do
  let r ← FreeSys.call (PolyOp.observe (.childReap child false)).toSys hProc
  match retries, r with
  | n+1, .err .EINTR | n+1, .wouldBlock _ | n+1, .ok none => reap child n
  | _, _ => return ()

/-- Consume an openOutput handle once, including after a write failure. Send
    EOF before waiting for the pager. The stdout fallback owns no descriptors. -/
def finishOutput (handle : Option (Fd × Fd)) : FreeSys CoreCaps Unit := do
  match handle with
  | none => return ()
  | some (wr, child) =>
    closeFd wr
    reap child 8
    closeFd child

end CsView.Pager
