import Amber.Types
import Amber.Platform
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Amber.Term
open LojitaCtx.Posix Amber.Types Amber.Platform

structure Info where
  name : String
  colors : Nat
  reset : Bytes
  palette : List Bytes
  deriving Inhabited

private def read16 (v : Array UInt8) (p : Nat) : Nat :=
  v[p]!.toNat + 256 * v[p+1]!.toNat

private def withoutDelays (xs : Bytes) : Bytes := go xs false []
where
  go : Bytes → Bool → Bytes → Bytes
    | [], _, r => r.reverse
    | 36 :: 60 :: rest, false, r => go rest true r
    | x :: rest, true, r => go rest (x != 62) r
    | x :: rest, false, r => go rest false (x::r)

private def ansi (n : Nat) : Bytes := b ("\x1b[" ++ toString n ++ "m")

private def code (colors : Nat) (fmt : String) (i : Nat) :=
  let col := if colors >= 16 then i else i % 8
  if fmt.startsWith "\x1b[38;5;%p1%d" then b ("\x1b[38;5;" ++ toString col ++ "m")
  else if col < 8 then ansi (30+col)
  else ansi (90+col-8)

def decode (term : String) (bytes : Bytes) : Option Info := Id.run do
  let v := bytes.toArray
  if v.size < 12 then return none
  let magic := read16 v 0
  if magic != 0x11a && magic != 0x21e then return none
  let width := if magic == 0x11a then 2 else 4
  let start := 12 + read16 v 2 + read16 v 4
  let nums := start + start % 2
  let offs := nums + width * read16 v 6
  let scount := read16 v 8
  let table := offs + 2*scount
  if table + read16 v 10 > v.size then return none
  let strCap := fun (idx : Nat) =>
    if idx >= scount then [] else
      let k := read16 v (offs+2*idx)
      if k >= read16 v 10 then [] else
        ((v.extract (table + k) (table + read16 v 10)).toList.takeWhile (· != 0))
  let fmt := strCap 359
  let n := if read16 v 6 > 13 then read16 v (nums+13*width) else 0
  let colors := if fmt.isEmpty || n >= 65534 then 0 else n
  let reset := withoutDelays (strCap 39)
  let pat := (String.fromUTF8? fmt.toByteArray).getD ""
  return some {name := term, colors, reset, palette := (List.range 16).map (code colors pat)}

private def firstDb (term : String) (candidates : List String) : F (Option Info) := do
  match candidates with
  | [] => return none
  | path :: rest =>
    let d ← readDoc (b path)
    if let .ok doc := d then
      if let some t := decode term doc.data then return some t
    firstDb term rest

def lookup (env : List (String × String)) : F (Option Info) := do
  let get := fun (k : String) => (env.lookup k).getD ""
  let term := get "TERM"
  if term.isEmpty || term.contains "/" || term == "." || term == ".." then return none
  let home := get "HOME"
  let extra := ((get "TERMINFO") :: (home ++ "/.terminfo") :: (get "TERMINFO_DIRS").splitOn ":").filter (!·.isEmpty)
  let paths := extra ++ ["/etc/terminfo","/lib/terminfo","/usr/share/terminfo","/usr/local/share/terminfo"]
  let part := (term.take 1).toString ++ "/" ++ term
  firstDb term (paths.map (· ++ "/" ++ part))

def color (t : Info) (idx : Nat) : Bytes := t.palette[idx]?.getD []

def finish (t : Info) (rc : UInt32) : F UInt32 := do
  if t.reset.isEmpty then return 1
  output 1 t.reset
  output 2 t.reset
  return rc

def tell (o : Opts) (t : Info) (notes : List (Bool × String)) : F Bool := do
  if o.color && t.colors == 0 && !notes.isEmpty then return false
  let (_, parts) := notes.foldl (init := (none, ([] : List Bytes))) fun (last,acc) (isErr,msg) =>
    let start := if o.color && last != some isErr then color t (if isErr then 9 else 14) else []
    (some isErr, b msg :: start :: acc)
  output 2 parts.reverse.flatten
  return true

end Amber.Term
