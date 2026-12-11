import JsV.RegexSyntax
namespace JsV.ScalarFormat

open JsV.RegexSyntax (dec hex number)

def monthDays (y : Nat) : Nat → Nat
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if y%4 == 0 && (y%100 != 0 || y%400 == 0) then 29 else 28
  | _ => 0

def date (s : String) : Bool :=
  match s.toList with
  | [a,b,c,d,'-',e,f,'-',g,h] =>
    let day := number [g,h]
    [a,b,c,d,e,f,g,h].all dec && 0 < day && day ≤ monthDays (number [a,b,c,d]) (number [e,f])
  | _ => false

-- Add this many minutes to the local clock, modulo 24h, to obtain UTC.
def offset : List Char → Option Nat
  | ['Z'] | ['z'] => some 0
  | [sign,a,b,':',c,d] =>
    let h := number [a,b]
    let m := number [c,d]
    if (sign == '+' || sign == '-') && [a,b,c,d].all dec && h < 24 && m < 60 then
      let v := 60*h+m
      some (if sign == '+' then 1440-v else v)
    else none
  | _ => none

def fracZone : List Char → Option Nat
  | '.' :: cs => if cs.head?.any dec then offset (cs.dropWhile dec) else none
  | cs => offset cs

def time (s : String) : Bool :=
  match s.toList with
  | a :: b :: ':' :: c :: d :: ':' :: e :: f :: tail =>
    let h := number [a,b]
    let m := number [c,d]
    let sec := number [e,f]
    [a,b,c,d,e,f].all dec && h < 24 && m < 60 &&
      (fracZone tail).any fun off => sec < 60 || (sec == 60 && (h*60 + m + off)%1440 == 1439)
  | _ => false

def dateTime (s : String) : Bool :=
  let cs := s.toList
  match cs.drop 10 with
  | sep :: t => (sep == 'T' || sep == 't') && date (String.ofList (cs.take 10)) && time (String.ofList t)
  | [] => false

def component (tag : Char) (cs : List Char) : Bool × List Char :=
  if !cs.head?.any dec then (false,cs) else
    match cs.dropWhile dec with
    | c :: rest => if c == tag then (true,rest) else (false,cs)
    | [] => (false,cs)

def triple (cs : List Char) (x y z : Char) : Bool :=
  let (a,t) := component x cs
  let (b,u) := component y t
  let (c,v) := component z u
  v.isEmpty && (a || b || c) && !(a && c && !b)

def duration (s : String) : Bool :=
  match s.toList with
  | 'P' :: cs =>
    let (w,t) := component 'W' cs
    if w then t.isEmpty else
      let d := cs.takeWhile (· != 'T')
      match cs.dropWhile (· != 'T') with
      | [] => triple d 'Y' 'M' 'D'
      | _ :: ts => (d.isEmpty || triple d 'Y' 'M' 'D') && triple ts 'H' 'M' 'S'
  | _ => false

def uuid (s : String) : Bool :=
  let parts := (s.splitOn "-").map String.toList
  parts.map List.length == [8,4,4,4,12] && parts.all (·.all hex)

def ptrEscapes : List Char → Bool
  | [] => true
  | '~' :: '0' :: t | '~' :: '1' :: t => ptrEscapes t
  | '~' :: _ => false
  | _ :: t => ptrEscapes t

def pointerChars : List Char → Bool
  | [] => true
  | '/' :: t => ptrEscapes t
  | _ => false

def pointer (s : String) := pointerChars s.toList

def relativePointer (s : String) : Bool :=
  let t := s.toList
  let ds := t.takeWhile dec
  (!ds.isEmpty && (ds.head? != some '0' || ds.length == 1)) &&
  (let r := t.dropWhile dec
   r == ['#'] || pointerChars r)

end JsV.ScalarFormat
