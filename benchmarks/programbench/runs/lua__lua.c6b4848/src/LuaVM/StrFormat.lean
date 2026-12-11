import LuaVM.Types
import LuaVM.Number
import LuaVM.StrBase
import LuaVM.StrFloatFmt
namespace LuaVM.StrFormat
open LuaVM.Types LuaVM.StrBase LuaVM.StrFloatFmt

structure Spec where
  flags : List Char
  width : Option Nat
  prec : Option Nat
  kind : Char
  spelling : String

def decimalNat (cs : List Char) := cs.foldl (fun n c => n*10+(c.toNat-48)) 0

def spec (cs : List Char) : Except String (Spec × List Char) := do
  let flag := ("-+ #0".toList.contains ·)
  let flags := cs.takeWhile flag
  if flags.length > 5 then throw "invalid format (repeated flags)"
  let tail := cs.dropWhile flag
  let ws := tail.takeWhile asciiDigit
  let tail := tail.dropWhile asciiDigit
  let (precision,ps,tail) := match tail with
    | '.' :: more =>
      let ds := more.takeWhile asciiDigit
      (some (decimalNat ds),'.' :: ds,more.dropWhile asciiDigit)
    | _ => (none,[],tail)
  if ws.length > 2 || ps.length > 3 then throw "invalid format (width or precision too long)"
  let c :: rest := tail | throw "invalid conversion '%' to 'format'"
  let width := if ws.isEmpty then none else some (decimalNat ws)
  return (⟨flags,width,precision,c,String.ofList ('%' :: (flags ++ ws ++ ps ++ [c]))⟩,rest)

def checkFlags (s : Spec) (allowed : String) (canPrec := true) : M Unit := do
  if !(s.flags.all (allowed.toList.contains ·)) || (!canPrec && s.prec.isSome) then
    failLua ("invalid conversion specification: '" ++ s.spelling ++ "'")

def field (s : Spec) (pre body : String) (canZero := true) : String :=
  let n := s.width.getD 0 - (pre.length+body.length)
  let fill := String.ofList (List.replicate n ' ')
  if s.flags.contains '-' then pre ++ body ++ fill
  else if s.flags.contains '0' && canZero then pre ++ zeros n ++ body
  else fill ++ pre ++ body

def sign (s : Spec) (negative : Bool) := if negative then "-" else if s.flags.contains '+' then "+"
                                          else if s.flags.contains ' ' then " " else ""

def intField (s : Spec) (v : Int) : String := Id.run do
  let signed := s.kind == 'i' || s.kind == 'd'
  let hex := lower s.kind == 'x'
  let n := if signed then v.natAbs else (v % 18446744073709551616).toNat
  let radix := if hex then 16 else if s.kind == 'o' then 8 else 10
  let mut body := if s.prec == some 0 && n == 0 then "" else digits n radix
  body := pad0 (s.prec.getD 0) body
  if s.kind == 'X' then body := body.toUpper
  let mut pre := if signed then sign s (v < 0) else ""
  if s.flags.contains '#' then
    if hex && n != 0 then pre := if s.kind == 'x' then "0x" else "0X"
    if s.kind == 'o' && !body.startsWith "0" then pre := "0"
  return field s pre body s.prec.isNone

def quoteText (s : String) : String :=
  let rec go : List Char → List Char → List Char
    | [], rev => ('"' :: rev).reverse
    | c :: cs, rev =>
      if c == '"' || c == '\\' || c == '\n' then go cs (c :: '\\' :: rev)
      else if c.toNat < 32 || c.toNat == 127 then
        let num := toString c.toNat
        let esc := if (cs.head?.map asciiDigit).getD false then pad0 3 num else num
        go cs (esc.toList.reverse ++ '\\' :: rev)
      else go cs (c :: rev)
  String.ofList (go s.toList ['"'])

def literal (argNo : Nat) : Val → M String
  | .str s => pure (quoteText s)
  | .nil => pure "nil"
  | .bool b => pure (if b then "true" else "false")
  | .int n => pure (if n == -9223372036854775808 then "0x8000000000000000" else toString n)
  | .nan _ => pure "(0/0)"
  | .float f =>
    let neg := isNegative f
    if f.isNaN then pure "(0/0)"
    else if !f.isFinite then pure (if neg then "-1e9999" else "1e9999")
    else let (pre,body) := parts f 'a' none false
         pure ((if neg then "-" else "") ++ pre ++ body)
  | _ => bad "string.format" argNo "value has no literal form"

-- Stable VM identities; no host addresses enter the VM.
def pointer (v : Val) :=
  let fallback := fun (tag id : Nat) => "0x" ++ digits (16*(id+1)+tag) 16
  let address := fun (tag id : Nat) =>
    match (LuaVM.Number.showVal v).splitOn "0x" with
    | [_,s] =>
      if !s.isEmpty && s.toList.all (fun c => asciiDigit c || ('a' ≤ lower c && lower c ≤ 'f')) then
        "0x" ++ s
      else fallback tag id
    | _ => fallback tag id
  match v with
  | .tab i => address 1 i
  | .fn i => address 2 i
  | .file i => address 3 i
  | .thread i => address 4 i
  | .str s => fallback 5 (hash s).toNat
  | .native s => address 6 (hash s).toNat
  | _ => "(null)"

def item (invoke : Invoke) (s : Spec) (xs : List Val) (i : Nat) : M String := do
  let name := "string.format"
  let v := arg xs i
  match s.kind with
  | 'i' | 'd' | 'u' | 'o' | 'x' | 'X' =>
    let allowed := if s.kind == 'i' || s.kind == 'd' then "-+ 0" else if s.kind == 'u' then "-0" else "-#0"
    checkFlags s allowed
    return intField s (← intArg name xs i)
  | 'c' =>
    checkFlags s "-" false
    return field s "" (String.singleton (fromByte ((← intArg name xs i)%256).toNat))
  | 'a' | 'A' | 'e' | 'E' | 'f' | 'g' | 'G' =>
    checkFlags s "-+#0 "
    let f ← floatArg name xs i
    let (pre,body) := parts f s.kind s.prec (s.flags.contains '#')
    return field s (sign s (((v.nanBits?).map (fun u => decide (u >= 0x8000000000000000))).getD (isNegative f)) ++ pre) body f.isFinite
  | 's' =>
    checkFlags s "-"
    let text ← stringify invoke v
    if s.spelling == "%s" then return text
    if text.toList.contains (Char.ofNat 0) then bad name i "string contains zeros"
    let body := match s.prec with | some p => (text.take p).toString | none => text
    return field s "" body
  | 'q' =>
    if s.spelling != "%q" then failLua "specifier '%q' cannot have modifiers"
    literal i v
  | 'p' => do
    checkFlags s "-" false
    return field s "" (pointer v)
  | _ => failLua ("invalid conversion '" ++ s.spelling ++ "' to 'format'")

def run (invoke : Invoke) (xs : List Val) : M (List Val) := do
  let name := "string.format"
  let fmt := (← strArg name xs 1).toList
  let rec render : Nat → List Char → Nat → List String → M String
    | 0, _, _, acc | _, [], _, acc => pure (String.join acc.reverse)
    | k+1, '%' :: '%' :: cs, i, acc => render k cs i ("%" :: acc)
    | k+1, '%' :: cs, i, acc => do
      if i > xs.length then bad name i "no value"
      let (s,rest) ← match spec cs with | .ok x => pure x | .error msg => failLua msg
      let text ← item invoke s xs i
      render k rest (i+1) (text :: acc)
    | k+1, cs, i, acc =>
      let plain := cs.takeWhile (· != '%')
      render k (cs.dropWhile (· != '%')) i (String.ofList plain :: acc)
  return [.str (← render fmt.length fmt 2 [])]

end LuaVM.StrFormat
