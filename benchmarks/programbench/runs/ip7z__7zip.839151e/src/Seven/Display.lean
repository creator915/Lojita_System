import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Seven.Types
import Seven.Cli
import Seven.Fs
namespace Seven.Display
open LojitaCtx.Posix Seven.Types Seven.Cli Seven.Fs

def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def progFd (o : Options) : M Nat := do
  if o.has "-bd" then return 0
  if let some n := o.val? "-bsp" then return n.toNat?.getD 0
  let fd := defaultFd o
  if fd == 0 then return 0
  if let .ok true ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys hTty then return fd
  return 0

def pad (c : Char) (n : Nat) (s : String) := String.ofList (List.replicate (n-s.length) c) ++ s
def pulseStr (s : String) :=
  let n := s.length
  let bs := String.ofList (List.replicate n (Char.ofNat 8))
  s ++ bs ++ String.ofList (List.replicate n ' ') ++ bs
def pulse (fd : Nat) (s : String) : M Unit :=
  if fd == 0 then pure () else printTo fd (pulseStr s)

def procTimes : M (Nat × Nat × Nat) := do
  let .ok xs ← file "/proc/self/stat" | return (0,0,0)
  let fields := (((str xs).splitOn ") ").getLastD "").splitOn " "
  let u := ((fields[11]?).bind String.toNat?).getD 0
  let k := ((fields[12]?).bind String.toNat?).getD 0
  let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  let .ok now := r | return (k,u,0)
  return (k,u,(now : Nat)/10000000)

def printTimes (fd : Nat) (s t : Nat × Nat × Nat) : M Unit := do
  let k := t.1-s.1
  let u := t.2.1-s.2.1
  let wall := t.2.2-s.2.2
  let line := fun (label : String) (n pc : Nat) => label ++ " Time = " ++ pad ' ' 9 (toString (n/100) ++ "." ++ pad '0' 3 (toString (n%100*10))) ++ " = " ++ pad ' ' 4 (toString pc) ++ "%\n"
  printTo fd ("\n" ++ line "Kernel " k (100*k/max 1 wall) ++ line "User   " u (100*u/max 1 wall) ++ line "Process" (k+u) (100*(k+u)/max 1 wall) ++ line "Global " wall 100)

end Seven.Display
