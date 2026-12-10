import LojitaCtx.Posix.Types
namespace Tuc.RegexTables

-- Packed sorted scalar tables. A key uses four base64 digits. Membership
-- tables alternate inclusive starts and exclusive ends. Tagged tables add
-- one digit giving the value valid from each key up to the next.
def digit (t : ByteArray) (i : Nat) : Nat :=
  let b := (t[i]?.getD 0).toNat
  if b >= 97 then b-71 else if b >= 65 then b-65
  else if b >= 48 then b+4 else if b == 43 then 62 else 63

def key (t : ByteArray) (i : Nat) : Nat :=
  ((digit t i * 64 + digit t (i+1)) * 64 + digit t (i+2)) * 64 + digit t (i+3)

def upper (t : ByteArray) (w n : Nat) : Nat :=
  let len := t.size / w
  go (len.log2+2) 0 len
where
  go : Nat → Nat → Nat → Nat
    | 0, l, _ => l
    | k+1, l, r =>
      if l >= r then l else
      let m := (l+r)/2
      if key t (m*w) <= n then go k (m+1) r else go k l m

def inside (t : ByteArray) (n : Nat) : Bool := upper t 4 n % 2 == 1

def tag (t : ByteArray) (n : Nat) : Nat :=
  digit t ((upper t 5 n - 1) * 5 + 4)

end Tuc.RegexTables
