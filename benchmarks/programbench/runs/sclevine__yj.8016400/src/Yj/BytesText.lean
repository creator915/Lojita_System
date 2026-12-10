import LojitaCtx.Posix.Types
namespace Yj.BytesText

-- Each malformed octet has its own replacement, as in encoding/json.
def unitsAux (acc : List (Option Char)) : List UInt8 → List (Option Char)
  | [] => acc.reverse
  | a :: tail =>
    let n := a.toNat
    let cont := fun (b : UInt8) => b.toNat >= 128 && b.toNat < 192
    let bad := fun _ : Unit => unitsAux (none :: acc) tail
    let put := fun cp => some (Char.ofNat cp) :: acc
    if n < 128 then unitsAux (put n) tail
    else match tail with
      | b :: t =>
        let p := n % 32 * 64 + b.toNat % 64
        if n >= 194 && n < 224 && cont b then unitsAux (put p) t
        else match t with
          | c :: u =>
            let q := (n%16 * 64 + b.toNat%64)*64 + c.toNat%64
            if n >= 224 && n < 240 && cont b && cont c && q >= 2048 && (q < 55296 || q > 57343) then
              unitsAux (put q) u
            else match u with
              | d :: v =>
                let r := ((n%8 * 64 + b.toNat%64)*64 + c.toNat%64)*64 + d.toNat%64
                if n >= 240 && n <= 244 && cont b && cont c && cont d && r >= 65536 && r <= 1114111 then
                  unitsAux (put r) v
                else bad ()
              | [] => bad ()
          | [] => bad ()
      | [] => bad ()

def lossy (bs : List UInt8) := String.ofList ((unitsAux [] bs).map (·.getD (Char.ofNat 65533)))

def digit (n : Nat) : Char :=
  if n < 26 then Char.ofNat (65+n) else if n < 52 then Char.ofNat (97+n-26)
  else if n < 62 then Char.ofNat (48+n-52) else if n == 62 then '+' else '/'

def encode : List UInt8 → List Char
  | [] => []
  | [a] => [digit (a.toNat/4), digit (a.toNat%4*16), '=', '=']
  | [a,b] => [digit (a.toNat/4), digit (a.toNat%4*16+b.toNat/16), digit (b.toNat%16*4), '=']
  | a :: b :: c :: xs =>
    digit (a.toNat/4) :: digit (a.toNat%4*16+b.toNat/16) ::
      digit (b.toNat%16*4+c.toNat/64) :: digit (c.toNat%64) :: encode xs

def base64Lines (n : Nat) (rev : List Char) : List Char → List String
  | [] => if rev.isEmpty then [] else [String.ofList rev.reverse]
  | c :: cs => if n >= 69 then String.ofList ((c::rev).reverse) :: base64Lines 0 [] cs
               else base64Lines (n+1) (c::rev) cs

def yamlBinary (indent : String) (bs : List UInt8) : String :=
  let cs := encode bs
  if cs.length <= 70 then "!!binary " ++ String.ofList cs ++ "\n"
  else "!!binary |\n" ++ String.join ((base64Lines 0 [] cs).map fun s => indent ++ s ++ "\n")

end Yj.BytesText
