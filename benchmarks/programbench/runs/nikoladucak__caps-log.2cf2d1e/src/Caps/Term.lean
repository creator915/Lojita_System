import Caps.Types
import Caps.Runtime
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Tty
namespace Caps.Term
open LojitaCtx.Posix Caps.Types Caps.Runtime

def arguments : M (List String) := do
  let .ok args ← call (.getAttr .args) hEnv | return []
  return args.map str

def environment : M Pairs := do
  let .ok vars ← call (.getAttr .environ) hEnv | return []
  return vars.map fun p => (str p.1, str p.2)

def unixTime : M Nat := do
  let .ok ns ← call (.getAttr (.clock true)) hClock | return 0
  return Nat.div ns 1000000000

def screenSize : M Winsize := do
  let .ok size ← call (.getAttr (.ttyWinsize 1)) hTty | return {}
  return ⟨max 1 size.rows, max 1 size.cols⟩

def enter : M (Option Termios) := do
  let .ok t ← call (.getAttr (.ttyAttr 0)) hTty | return none
  let raw : Termios := { t with icanon := false, echo := false, isig := false, icrnl := false, vmin := 1, vtime := 0 }
  let _ ← call (.setAttr (.ttyAttr 0 .now raw)) hTty
  return some t

def restore (saved : Option Termios) : M Unit := do
  if let some t := saved then
    let _ ← call (.setAttr (.ttyAttr 0 .now t)) hTty

def splitKeys (s : String) : List String :=
  let chars := s.toList
  let (_, pending, doneKeys) := chars.foldl (fun (acc : Nat × List Char × List String) c =>
    let (mode, buf, keys) := acc
    if mode == 0 then
      if c.toNat == 27 then (1, [c], keys)
      else (0, [], String.singleton c :: keys)
    else if mode == 1 then
      if c == '[' || c == 'O' then (2, c :: buf, keys)
      else (0, [], String.singleton c :: String.ofList buf.reverse :: keys)
    else if c.toNat >= 64 && c.toNat < 127 then
      (0, [], String.ofList (c :: buf).reverse :: keys)
    else (2, c :: buf, keys)) (0, [], [])
  doneKeys.reverse ++ (if pending.isEmpty then [] else [String.ofList pending.reverse])

structure Input where
  keys : List String := []
  resize : Bool := false
  eof : Bool := false
  deriving Inhabited

def pollKeys (waitMs : Nat) : M Input := do
  let ready ← call (.await (.poll [⟨0, 1⟩] (some waitMs) true)) hIo
  let sigs ← call (.observe .signals) hClock
  let sigmask : Nat := match sigs with | .ok n => n | _ => 0
  if sigmask &&& 13 != 0 then return {keys := ["\x03"]}
  let resized := sigmask &&& 2 != 0
  match ready with
  | .ok (mask :: _) =>
    if Nat.land mask 17 != 0 then
      let .ok bytes ← call (.observe (.stream 0 4096 none)) hIo | return {resize := resized}
      return {keys := splitKeys (str bytes.data.toList), resize := resized, eof := bytes.isEmpty}
    return {resize := resized}
  | _ => return {resize := resized}

def rest (ms : Nat) : M Unit := do
  let _ ← call (.await (.poll [] (some ms) true)) hIo

end Caps.Term
