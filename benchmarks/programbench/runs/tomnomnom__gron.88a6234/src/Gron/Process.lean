import Gron.Types
import LojitaCtx.Posix.Types
namespace Gron.Process
open Gron.Types

structure Handlers where
  parse : String → Except String J
  render : Opts → Path → J → String
  reverse : Opts → String → Result

private def continuation (b : UInt8) : Bool := b >= 128 && b < 192

private def recoverUtf8 : Nat → List UInt8 → List Char → String
  | 0, _, rev | _ + 1, [], rev => String.ofList rev.reverse
  | n + 1, a :: l, rev =>
    let bad := '�' :: rev
    if a < 128 then recoverUtf8 n l (Char.ofNat a.toNat :: rev)
    else match l with
    | b :: tl =>
      if !continuation b then recoverUtf8 n l bad
      else if 194 <= a && a < 224 then
        recoverUtf8 n tl (Char.ofNat ((a.toNat - 192)*64 + (b.toNat - 128)) :: rev)
      else match tl with
        | c :: tt =>
          if !continuation c then recoverUtf8 n l bad
          else if 224 <= a && a < 240 &&
                  (a != 224 || b >= 160) && (a != 237 || b < 160) then
            recoverUtf8 n tt (Char.ofNat (((a.toNat - 224)*64 + (b.toNat - 128))*64 + (c.toNat-128)) :: rev)
          else match tt with
            | d :: rest =>
              if 240 <= a && a <= 244 && continuation d &&
                  (a != 240 || b >= 144) && (a != 244 || b < 144) then
                let cp := (((a.toNat - 240)*64 + (b.toNat - 128))*64 + (c.toNat-128))*64 + (d.toNat-128)
                recoverUtf8 n rest (Char.ofNat cp :: rev)
              else recoverUtf8 n l bad
            | [] => recoverUtf8 n l bad
        | [] => recoverUtf8 n l bad
    | [] => recoverUtf8 n l bad

def decode (bs : ByteArray) : String :=
  match String.fromUTF8? bs with
  | some s => s
  | none => recoverUtf8 bs.size bs.data.toList []

def single (h : Handlers) (o : Opts) (p : Path) (s : String) : Result :=
  match h.parse s with
  | .error e => { err := "failed to form statements: " ++ e ++ "\n", code := 3 }
  | .ok j => { out := h.render o p j }

def header (h : Handlers) (o : Opts) : String := h.render o [] (.arr [])

def streamErr (msg : String) : Result :=
  { err := "error reading multiline input: " ++ msg ++ ": %!s(MISSING)\n", code := 3 }

def lineTooLong := streamErr "bufio.Scanner: token too long"

def streamLine (h : Handlers) (o : Opts) (i : Nat) (s : String) : Result :=
  if s.utf8ByteSize >= 1048576 then lineTooLong
  else
    let line := if s.endsWith "\r" then (s.dropEnd 1).toString else s
    single h o [.index i] line

private def collectLines (h : Handlers) (o : Opts) (idx : Nat) (soFar : String) :
    List String → Result
  | [] => {out := soFar}
  | s :: more =>
    let res := streamLine h o idx s
    if res.code != 0 then {res with out := soFar ++ res.out}
    else collectLines h o (idx+1) (soFar ++ res.out) more

def whole (h : Handlers) (o : Opts) (s : String) : Result :=
  if o.ungron || o.values then h.reverse o s
  else if o.stream then
    let lines := s.splitOn "\n"
    let body := if s.isEmpty || s.endsWith "\n" then lines.dropLast else lines
    collectLines h o 0 (header h o) body
  else single h o [] s

end Gron.Process
