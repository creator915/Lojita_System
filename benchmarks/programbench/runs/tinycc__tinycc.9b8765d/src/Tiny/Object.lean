import Tiny.Types
import Tiny.Native
import Tiny.Archive
import LojitaCtx.Posix.Types
namespace Tiny.Object
open Tiny.Types LojitaCtx.Posix

private def z (n : Nat) : Bytes := List.replicate n 0
private def le (w n : Nat) : Bytes :=
  (List.range w).map fun i => UInt8.ofNat (n >>> (8*i))
private def word (n : Nat) := le 4 n
private def quad (n : Nat) := le 8 n
private def align (n a : Nat) := (n + a - 1) / a * a
private def pad (b : Bytes) (a : Nat) := b ++ z (align b.length a - b.length)
private def cstr (s : String) := bytes s ++ [0]

private structure Sym where
  name : String := ""
  idx : Nat := 0
  off : Nat := 0
  info : Nat := 0
  sec : Nat := 0
  pos : Nat := 0
  size : Nat := 0
  deriving Inhabited

private def Sym.encode (s : Sym) :=
  word s.off ++ le 2 s.info ++ le 2 s.sec ++ quad s.pos ++ quad s.size

private structure Rel where
  sec : Nat
  pos : Nat
  kind : Nat
  idx : Nat
  add : Nat

private def cie : Bytes :=
  [20,0,0,0,0,0,0,0,1,122,82,0,1,120,16,1,27,12,7,8,144,1,0,0]

private structure Obj where
  code : Bytes := []
  dat : Bytes := []
  ro : Bytes := []
  bss : Nat := 0
  syms : List Sym := [{}]
  names : Bytes := [0]
  rels : List Rel := []
  unwind : Bool := true
  debugInfo : Bool := false
  stab : Bytes := []
  stabstr : Bytes := [0]
  sectionIdx : Nat := 0
  lastLine : Nat := 0
  frames : Bytes := cie
  serial : Nat := 3
  first : Nat := 1
  common : Bool := false
  protos : List String := []

private def Obj.find (o : Obj) (n : String) : Option Sym :=
  o.syms.find? fun s => s.name == n && (s.info >= 16 || s.idx >= o.first)

private def Obj.put (o : Obj) (s : Sym) : Obj × Nat := Id.run do
  if s.info >= 16 then
    if let some old := o.find s.name then
      if s.sec == 0 || (old.sec != 0 && old.sec != 65522 && s.sec == 65522) then
        return (o, old.idx)
      let t := {s with idx := old.idx, off := old.off}
      return ({o with syms := o.syms.set old.idx t},old.idx)
  let i := o.syms.length
  let off := if s.name.isEmpty then 0 else o.names.length
  let names := if off == 0 then o.names else o.names ++ cstr s.name
  return ({o with syms := o.syms ++ [{s with idx := i, off}], names}, i)

private def Obj.ins (o : Obj) (b : Bytes) := {o with code := o.code ++ b}
private def neg4 : Nat := 18446744073709551612

private def Obj.ref (o : Obj) (b : Bytes) (k i : Nat) : Obj :=
  {o with code := o.code ++ b ++ z 4,
          rels := o.rels ++ [⟨1,o.code.length + b.length,k,i,neg4⟩]}

private def Obj.literal (o : Obj) (b : Bytes) : Obj × Nat :=
  let n := "L." ++ toString o.serial
  let s : Sym := {name := n, info := 1, sec := 3, pos := o.ro.length, size := b.length}
  ({o with ro := o.ro ++ b, serial := o.serial + 1} : Obj).put s

private def Obj.frame (o : Obj) (p n : Nat) : Obj := Id.run do
  if !o.unwind then return o
  let (o,i) := o.put {info := 3, sec := 1}
  let h := o.frames.length
  let f := word 32 ++ word (h+4) ++ word p ++ word n ++
    [0,65,14,16,134,2,67,13,6,4] ++ word (n-5) ++ [12,7,8,0,0,0]
  return {o with frames := o.frames ++ f, rels := o.rels ++ [⟨if o.debugInfo then 9 else 7,h+8,2,i,0⟩]}

private structure Section where
  name : String
  ty : Nat
  flags : Nat
  data : Bytes
  link : Nat := 0
  info : Nat := 0
  width : Nat := 0
  bss : Nat := 0

private def Section.header (s : Section) (name pos : Nat) :=
  word name ++ word s.ty ++ quad s.flags ++ quad 0 ++ quad pos ++
  quad (s.data.length + s.bss) ++ word s.link ++ word s.info ++
  quad (if s.ty == 3 then 1 else if s.name == ".stab" then 4 else 8) ++ quad s.width

private def sections (o : Obj) : List Section := Id.run do
  let (ls,gs) := o.syms.partition (·.info < 16)
  let syms := ls ++ gs
  let mut secs : List Section := [
    {name := ".text", ty := 1, flags := 6, data := o.code},
    {name := ".data", ty := 1, flags := 3, data := o.dat},
    {name := ".data.ro", ty := 1, flags := 2, data := o.ro},
    {name := ".bss", ty := 8, flags := 3, data := [], bss := o.bss},
    {name := ".symtab", ty := 2, flags := 0, data := syms.flatMap Sym.encode,
     link := 6, info := ls.length, width := 24},
    {name := ".strtab", ty := 3, flags := 0, data := o.names}]
  if o.debugInfo then
    secs := secs ++ [{name := ".stab", ty := 1, flags := 0, link := 8, width := 12, data := o.stab},
                     {name := ".stabstr", ty := 3, flags := 0, data := o.stabstr}]
  if o.unwind then
    secs := secs ++ [{name := ".eh_frame", ty := 1, flags := 2, data := o.frames}]
  for k in (o.rels.map Rel.sec).eraseDups do
    let name := ".rela" ++ ((secs[k-1]?).map Section.name).getD ""
    let data := (o.rels.filter (·.sec == k)).flatMap fun r =>
      quad r.pos ++ word r.kind ++ word (syms.findIdx (·.idx == r.idx)) ++ quad r.add
    secs := secs ++ [{name, ty := 4, flags := 0, data, link := 5, info := k, width := 24}]
  let ns := [0] ++ secs.flatMap (fun s => cstr s.name) ++ cstr ".shstrtab"
  return secs ++ [{name := ".shstrtab", ty := 3, flags := 0, data := ns}]

private def elf (o : Obj) : Bytes := Id.run do
  let secs := sections o
  let n := secs.length
  let head : Bytes := [127,69,76,70,2,1,1] ++ z 9 ++ [1,0,62,0,1] ++
    z 19 ++ quad 64 ++ word 0 ++ [64,0,0,0,0,0,64,0] ++ le 2 (n+1) ++ le 2 n
  let mut headers := head ++ z 64
  let mut body : Bytes := []
  let mut name := 1
  for s in secs do
    body := pad body 16
    headers := headers ++ s.header name ((n+2)*64 + body.length)
    body := body ++ s.data
    name := name + s.name.utf8ByteSize + 1
  return headers ++ body

private abbrev Toks := List String

private def wordChar (c : Char) := c.isAlphanum || c == '_' || c == '$'

private def operators : Toks := ["||","&&","==","!=","<=",">=","<<",">>","++","--","+=","-=","*=","/=","%=","|=","&=","^=","->"]

private def lex (s : String) : Toks := Id.run do
  let mut ts := []
  let mut t := ""
  let mut q := ' '
  let mut esc := false
  let mut line := false
  let mut block := false
  let mut prev := ' '
  for c in s.toList do
    if line then
      line := c != '\n'
    else if block then
      block := !(prev == '*' && c == '/')
    else if q != ' ' then
      t := t.push c
      if !esc && c == q then
        ts := t :: ts
        t := ""
        q := ' '
      esc := !esc && c == '\\'
    else if wordChar c then t := t.push c
    else
      if !t.isEmpty then
        ts := t :: ts
        t := ""
      if c == '"' || c == '\'' then
        t := String.singleton c
        q := c
        esc := false
      else if !c.isWhitespace then
        let both := (String.singleton prev).push c
        if (both == "//" || both == "/*") && ts.head? == some "/" then
          ts := ts.drop 1
          line := c == '/'
          block := !line
        else if operators.contains both && ts.head? == some (String.singleton prev) then
          ts := both :: ts.drop 1
        else ts := String.singleton c :: ts
    prev := c
  return (if t.isEmpty then ts else t :: ts).reverse

private def digit (c : Char) :=
  if c.isDigit then c.toNat - 48 else
  if c.toLower >= 'a' && c.toLower <= 'f' then c.toLower.toNat - 87 else 100

private def radix (n : Nat) (cs : List Char) :=
  (cs.takeWhile (digit · < n)).foldl (fun a c => a*n + digit c) 0

private def decode (t : String) : Bytes := Id.run do
  let cs := (t.toList.drop 1).dropLast
  let mut b := []
  let mut esc := false
  let mut skip := 0
  for i in [:cs.length] do
    if skip > 0 then
      skip := skip - 1
      continue
    let c := cs[i]!
    if esc then
      let mut n := c.toNat
      if c == 'x' || digit c < 8 then
        let hex := c == 'x'
        let r := if hex then 16 else 8
        let ds := ((cs.drop (if hex then i+1 else i)).take (if hex then 8 else 3)).takeWhile (digit · < r)
        n := radix r ds
        skip := if hex then ds.length else ds.length-1
      else
        n := match c with
        | 'n' => 10 | 'r' => 13 | 't' => 9 | 'b' => 8 | 'a' => 7
        | 'f' => 12 | 'v' => 11 | 'e' => 27 | _ => n
      b := b ++ [UInt8.ofNat n]
      esc := false
    else if c == '\\' then esc := true
    else b := b ++ bytes (String.singleton c)
  return b

private def number (t : String) : Option Nat := do
  if t.startsWith "'" then return ((decode t).headD 0).toNat
  guard ((t.toList.headD ' ').isDigit)
  let cs := t.toLower.toList
  match cs with
  | '0' :: 'x' :: ds => return radix 16 ds
  | '0' :: 'b' :: ds => return radix 2 ds
  | '0' :: ds => return radix 8 ds
  | _ => return radix 10 cs

private def depth (d : Nat) (t : String) :=
  if ["(","[","{"].contains t then d+1
  else if [")","]","}"].contains t then d-1 else d

private def split (xs : Toks) (sep : String) (top := false) : List Toks := Id.run do
  let mut ys := []
  let mut acc := []
  let mut d := 0
  let mut body := false
  for t in xs do
    if top && d == 0 && t == "{" && acc.head? == some ")" then body := true
    d := depth d t
    if d == 0 && (t == sep || body) then
      let part := if body then t :: acc else acc
      if !part.isEmpty then ys := part.reverse :: ys
      acc := []
      body := false
    else acc := t :: acc
  return (if acc.isEmpty then ys else acc.reverse :: ys).reverse

private def after (xs : Toks) (s : String) := (xs.dropWhile (· != s)).drop 1
private def before (xs : Toks) (s : String) := xs.takeWhile (· != s)
private def inner (xs : Toks) := (xs.drop 1).dropLast

private def types : Toks := ["int","char","short","long","void","float","double","signed",
  "unsigned","const","volatile","restrict","extern","static","inline","_Bool",
  "__inline","__inline__","register","auto","size_t"]

private def width (ts : Toks) :=
  if ts.contains "*" || ts.contains "long" || ts.contains "double" || ts.contains "size_t" then 8
  else if ts.contains "char" || ts.contains "_Bool" then 1
  else if ts.contains "short" then 2 else 4

private def prec (t : String) : Nat :=
  match t with
  | "||" => 1 | "&&" => 2 | "|" => 3 | "^" => 4 | "&" => 5
  | "==" | "!=" => 6 | ">" | "<" | ">=" | "<=" => 7
  | "<<" | ">>" => 8 | "+" | "-" => 9 | "*" | "/" | "%" => 10 | _ => 100

private def root (xs : Toks) : Option (Toks × String × Toks) := Id.run do
  let mut d := 0
  let mut p := 11
  let mut k := 0
  let mut prev := ""
  let mut i := 0
  for t in xs do
    if i > 0 && d == 0 && prec t <= p && prec prev == 100 then
      p := prec t
      k := i
    d := depth d t
    prev := t
    i := i+1
  if k == 0 then return none
  return some (xs.take k, xs[k]!, xs.drop (k+1))

private def modulus : Nat := 18446744073709551616

private def binVal (a : Nat) (op : String) (b : Nat) : Nat :=
  let signed (x : Nat) := if x >= modulus/2 then (x : Int) - modulus else (x : Int)
  let r : Nat := match op with
  | "+" => a+b | "-" => a+modulus-b | "*" => a*b
  | "/" => ((signed a).tdiv (signed b) + modulus).toNat
  | "%" => ((signed a).tmod (signed b) + modulus).toNat
  | "&" => a &&& b | "|" => a ||| b | "^" => a ^^^ b
  | "<<" => a <<< (b%64) | ">>" => a >>> (b%64)
  | _ => Bool.toNat <| match op with
    | "==" => a == b | "!=" => a != b | "<" => signed a < signed b
    | "<=" => signed a <= signed b | ">" => signed a > signed b
    | ">=" => signed a >= signed b | "&&" => a != 0 && b != 0
    | _ => a != 0 || b != 0
  r % modulus

private def constant : Nat → Toks → Option Nat
  | 0, _ => none
  | fuel+1, xs => do
    if let [x] := xs then return ← number x
    if let some (l,op,r) := root xs then
      let b ← constant fuel r
      if (op == "/" || op == "%") && b == 0 then return ← none
      return binVal (← constant fuel l) op b
    match xs with
    | ["(",x,")"] => number x
    | "(" :: ty :: ")" :: rest => if types.contains ty then constant fuel rest else none
    | "(" :: _ => constant fuel (inner xs)
    | "-" :: r => return binVal 0 "-" (← constant fuel r)
    | "+" :: r => constant fuel r
    | "~" :: r => return modulus-1-(← constant fuel r)
    | "!" :: r => return Bool.toNat ((← constant fuel r) == 0)
    | "sizeof" :: r =>
      if let some s := r.find? (·.startsWith "\"") then return (decode s).length + 1
      return width r
    | _ => none

private def val (xs : Toks) := (constant 64 xs).getD 0

private def strings (ts : Toks) := (ts.filter (·.startsWith "\"")).flatMap decode ++ [0]

private def global (o : Obj) (xs : Toks) : Obj := Id.run do
  let left := before xs "="
  let init := after xs "="
  if init.isEmpty && left.contains "extern" then return o
  let decl := before left "["
  let name := decl.getLast?.getD ""
  if name.isEmpty || types.contains name then return o
  let w := width decl
  let arr := left.contains "["
  let isStr := (init.headD "").startsWith "\""
  let body := if init.head? == some "{" then inner init else init
  let raw := if arr && isStr then strings init else
    (split body ",").flatMap fun v => le w (val v)
  let count := val (before (after left "[") "]")
  let size := if !arr then w else if count == 0 then raw.length else w*count
  let info := if decl.contains "static" then 1 else 17
  let common := o.common && info == 17
  let sec := if init.isEmpty then (if common then 65522 else 4)
    else if decl.contains "const" && !decl.contains "*" then 3 else 2
  let base := match sec with
    | 2 => o.dat.length | 3 => o.ro.length | 4 => o.bss | _ => w
  let pos := align base w
  let (o,_) := o.put {name, info, sec, pos, size}
  if sec == 4 then return {o with bss := pos+size}
  if sec == 65522 then return o
  if size > 16777216 then return o
  let data := z (pos-base) ++ raw.take size ++ z (size-raw.length)
  if sec == 3 then return {o with ro := o.ro ++ data}
  let o := {o with dat := o.dat ++ data}
  if w == 8 && (isStr || init.head? == some "&") then
    let (o,i) := if isStr then o.literal (strings init)
      else o.put {name := init[1]?.getD "", info := 16}
    return {o with rels := o.rels ++ [⟨2,pos,1,i,0⟩]}
  return o

private structure Var where
  name : String
  w : Nat
  atOfs : Nat

private def byte (n : Nat) := UInt8.ofNat n
private def rex (w : Nat) : Bytes := if w == 8 then [72] else []
private def mem (op : Bytes) (r ofs : Nat) : Bytes :=
  if ofs <= 128 then op ++ [byte (69+8*r), byte (256-ofs)]
  else op ++ [byte (133+8*r)] ++ word (modulus-ofs)
private def loadOp (w : Nat) : Bytes :=
  if w == 1 then [15,190] else if w == 2 then [15,191] else rex w ++ [139]

private def imm (r n : Nat) (wide := false) : Bytes :=
  if wide && n >= 4294967296 then [72,byte (184+r)] ++ quad n else [byte (184+r)] ++ word n

private def accessVar (o : Obj) (vs : List Var) (x : String) (r : Nat) (addr : Bool) : Obj := Id.run do
  if let some v := vs.find? (·.name == x) then
    return o.ins (mem (if addr then [72,141] else loadOp v.w) r v.atOfs)
  let (o,i) := match o.find x with
    | some s => (o,s.idx)
    | none => o.put {name := x, info := 16}
  let s := o.syms[i]!
  let w := if s.size == 0 || s.size > 8 then 4 else s.size
  let mode := byte (5+8*r)
  if s.info < 16 then
    return o.ref ((if addr then [72,141] else loadOp w) ++ [mode]) 2 i
  let o := o.ref [72,139,mode] 9 i
  return if addr then o else o.ins (loadOp w ++ [byte (9*r)])

private def group (op : String) : Nat :=
  match op with
  | "+" => 0 | "|" => 1 | "&" => 4 | "-" => 5 | "^" => 6 | _ => 7

private def cmpEnd (op : String) (r : Nat) : Bytes :=
  let cc := match op with
    | "==" => 148 | "!=" => 149 | "<" => 156 | "<=" => 158
    | ">" => 159 | ">=" => 157 | _ => 0
  if cc == 0 then [] else [15,byte cc,byte (192+r),15,182,byte (192+9*r)]

private def binImm (op : String) (r w n : Nat) : Bytes :=
  let small := n < 128 || n >= modulus-128
  let data := if small then [byte n] else word n
  let ext := rex w
  if op == "<<" || op == ">>" then
    ext ++ [193,byte ((if op == "<<" then 224 else 248)+r), byte n]
  else if op == "*" then
    if n > 0 && n &&& (n-1) == 0 then ext ++ [193,byte (224+r),byte n.log2]
    else ext ++ [if small then 107 else 105,byte (192+9*r)] ++ data
  else ext ++ [if small then 131 else 129,byte (192+8*group op+r)] ++ data ++ cmpEnd op r

private def binReg (op : String) (r w : Nat) : Bytes :=
  let ext := rex w
  if op == "*" then ext ++ [15,175,byte (193+9*r)]
  else if op == "/" || op == "%" then
    ext ++ [153] ++ ext ++ [247,249] ++ (if op == "%" then [137,208] else [])
  else if op == "<<" || op == ">>" then
    ext ++ [211,byte ((if op == "<<" then 224 else 248)+r)]
  else ext ++ [byte (1+8*group op),byte (200+9*r)] ++ cmpEnd op r

private def argMove (j : Nat) : Bytes :=
  match j with
  | 0 => [72,137,199] | 1 => [72,137,198] | 2 => [72,137,194]
  | 3 => [72,137,193] | 4 => [73,137,192] | _ => [73,137,193]

private def expr (vs : List Var) : Nat → Obj → Toks → Nat → Nat → Obj
  | 0, o, _, _, _ => o
  | fuel+1, o, xs, r, w => Id.run do
    let go := expr vs fuel
    if xs.isEmpty then return o
    if let some n := constant 64 xs then return o.ins (imm r n (w == 8))
    if let some (l,op,b) := root xs then
      if r == 0 && b[1]? == some "(" && l.length == 1 && op == "*" then
        let o := go o b 0 w
        let o := go o l 1 w
        return o.ins (rex w ++ [15,175,200] ++ rex w ++ [137,200])
      let o := go o l r w
      if let some n := constant 64 b then
        if (n == 0 && ["+","-","|","^"].contains op) || (n == 1 && ["*","/"].contains op) then return o
        if op != "/" && op != "%" then return o.ins (binImm op r w n)
      return (go o b (r+1) w).ins (binReg op r w)
    let x := xs.headD ""
    if x.startsWith "\"" then
      let (o,i) := o.literal (strings xs)
      return o.ref [72,141,byte (5+8*r)] 2 i
    if x == "(" then
      if types.contains (xs[1]?.getD "") && !(after xs ")").isEmpty then
        return go o (after xs ")") r w
      return go o (inner xs) r w
    if x == "&" then return accessVar o vs (xs[1]?.getD "") r true
    if ["-","!","~","*","+"].contains x then
      let o := go o (xs.drop 1) r (if x == "*" then 8 else w)
      return o.ins <| match x with
        | "-" => rex w ++ [247,byte (216+r)]
        | "~" => rex w ++ [247,byte (208+r)]
        | "!" => binImm "==" r w 0
        | "*" => loadOp w ++ [byte (9*r)]
        | _ => []
    if xs[1]? == some "(" then
      let args := split (inner (xs.drop 1)) ","
      let mut obj := o
      for (a,j) in args.zipIdx.reverse do
        obj := (go obj a 0 4).ins (argMove j)
      if !o.protos.contains x || x == "printf" then obj := obj.ins (imm 0 0)
      let (o',i) := match obj.find x with
        | some s => (obj,s.idx)
        | none => obj.put {name := x, info := 16}
      return o'.ref [232] 4 i
    return accessVar o vs x r false

private def argStore (j : Nat) : Bytes :=
  let reg := [7,6,2,1,0,1][j]?.getD 0
  mem [if j < 4 then 72 else 76,137] reg ((j+1)*8)

private def Obj.hole (o : Obj) (op : Bytes := [233]) : Obj × Nat :=
  (o.ins (op ++ z 4),o.code.length+op.length)

private def Obj.patch (o : Obj) (pos target : Nat) : Obj :=
  {o with code := o.code.take pos ++ word (modulus+target-pos-4) ++ o.code.drop (pos+4)}

private def Obj.back (o : Obj) (pos : Nat) : Obj :=
  if o.code.length+2 <= pos+128 then o.ins [235,byte (modulus+pos-o.code.length-2)]
  else o.ins (233 :: word (modulus+pos-o.code.length-5))

private def Obj.store (o : Obj) (vs : List Var) (x : String) : Obj := Id.run do
  if let some v := vs.find? (·.name == x) then
    let op := if v.w == 1 then [136] else if v.w == 2 then [102,137] else rex v.w ++ [137]
    return o.ins (mem op 0 v.atOfs)
  if let some s := o.find x then
    if s.info < 16 then return o.ref (rex s.size ++ [137,5]) 2 s.idx
    let o := o.ref [76,139,29] 9 s.idx
    return o.ins [if s.size == 8 then 73 else 65,137,3]
  return o

private def incDec (o : Obj) (vs : List Var) (x : String) (inc post use : Bool) :=
  let w := ((vs.find? (·.name == x)).map (·.w)).getD 4
  let o := accessVar o vs x 0 false
  let o := if post then o.ins (rex w ++ [137,193]) else o
  let o := (o.ins (binImm "+" 0 w (if inc then 1 else modulus-1))).store vs x
  if post && use then o.ins (rex w ++ [137,200]) else o

private def branchFalse (vs : List Var) (o : Obj) (test : Toks) : Obj × Nat := Id.run do
  let code := expr vs 64 o test 0 4
  let last := code.code.reverse.take 6
  if let [192,182,15,192,cc,15] := last then
    let code := {code with code := code.code.take (code.code.length-6)}
    return code.hole [15, (cc - 16) ^^^ 1]
  return (code.ins [131,248,0]).hole [15,132]

private def value (vs : List Var) (o : Obj) (xs : Toks) (w : Nat) : Obj := Id.run do
  if let [a,b] := xs then
    if a == "++" || a == "--" then return incDec o vs b (a == "++") false true
    if b == "++" || b == "--" then return incDec o vs a (b == "++") true true
  if xs.contains "?" && xs.contains ":" then
    let (o,no) := branchFalse vs o (before xs "?")
    let (o,yes) := o.hole
    let o := o.patch no o.code.length
    let lhs := before (after xs "?") ":"
    let rhs := after xs ":"
    if (lhs == ["1"] && rhs == ["0"]) || (lhs == ["0"] && rhs == ["1"]) then
      let (o,skip) := o.hole
      let o := o.patch yes o.code.length
      let o := o.ins (imm 0 (val lhs) ++ [235,5])
      return (o.patch skip o.code.length).ins (imm 0 (val rhs))
    let o := expr vs 64 o rhs 0 w
    let (o,donePos) := o.hole
    let o := o.patch yes o.code.length
    let o := expr vs 64 o (before (after xs "?") ":") 0 w
    return o.patch donePos o.code.length
  return expr vs 64 o xs 0 w

private structure Gen where
  obj : Obj
  vs : List Var
  space : Nat
  widthRet : Nat
  exits : List Nat := []
  breaks : List Nat := []
  cont : Nat := 0
  returned : Bool := false

private def simple (g : Gen) (stmt : Toks) : Gen := Id.run do
  let first := stmt.headD ""
  let o := g.obj
  if stmt.isEmpty then return g
  if first == "return" then return {g with obj := value g.vs o (stmt.drop 1) g.widthRet, returned := true}
  if first == "break" then
    let (obj,j) := o.hole
    return {g with obj, breaks := j::g.breaks}
  if first == "continue" then return {g with obj := o.back g.cont}
  if let [x,y] := stmt then
    if x == "++" || x == "--" then return {g with obj := incDec o g.vs y (x == "++") false false}
    if y == "++" || y == "--" then return {g with obj := incDec o g.vs x (y == "++") true false}
  let op := stmt[1]?.getD ""
  if ["+=","-=","*=","/=","%=","|=","&=","^="].contains op then
    let rhs := first :: (op.take 1).toString :: stmt.drop 2
    return {g with obj := (value g.vs o rhs 4).store g.vs first}
  if types.contains first then
    if stmt.contains "(" && !stmt.contains "=" then
      let name := (before stmt "(").getLast?.getD ""
      return {g with obj := {o with protos := name :: o.protos}}
    let base := stmt.takeWhile types.contains
    let mut cur := g
    for part in split (stmt.drop base.length) "," do
      let decl := base ++ before part "="
      let x := decl.getLast?.getD ""
      let w := width decl
      let space := align (cur.space+w) w
      let vs := (⟨x,w,space⟩ : Var) :: cur.vs
      let obj := if part.contains "=" then (value vs cur.obj (after part "=") w).store vs x else cur.obj
      cur := {cur with space,vs,obj}
    return cur
  if stmt.contains "=" then
    let x := (before stmt "=").getLast?.getD ""
    let w := ((g.vs.find? (·.name == x)).map (·.w)).getD 4
    return {g with obj := (value g.vs o (after stmt "=") w).store g.vs x}
  return {g with obj := value g.vs o stmt 4}

private def cutGroup (xs : Toks) : Toks × Toks := Id.run do
  let mut d := 0
  let mut n := 0
  for t in xs do
    d := depth d t
    n := n+1
    if d == 0 then break
  return ((xs.drop 1).take (n-2),xs.drop n)

private def exitJump (g : Gen) : Gen :=
  let (o,i) := g.obj.hole
  {g with obj := o, exits := i :: g.exits, returned := false}

-- Structured statements lower to code with pending forward references.
private def stmtCode : Nat → Gen → Toks → Gen × Toks
  | 0,g,_ => (g,[])
  | fuel+1,g,xs => Id.run do
    let head :: rest := xs | return (g,[])
    if head == "{" then
      let (body,tail) := cutGroup xs
      let mut cur := g
      let mut left := body
      for _ in [:body.length] do
        if left.isEmpty then break
        let (next,more) := stmtCode fuel cur left
        cur := next
        left := more
        if cur.returned then break
      return ({cur with vs := g.vs},tail)
    if head == "if" then
      let (test,thenPart) := cutGroup rest
      let (o,skip) := branchFalse g.vs g.obj test
      let (g,tail) := stmtCode fuel {g with obj := o} thenPart
      let g := if g.returned then exitJump g else g
      if tail.head? == some "else" then
        let jumped := g.exits.head? == some (g.obj.code.length-4)
        let (o,finish) := if jumped then (g.obj,0) else g.obj.hole
        let (g,tail) := stmtCode fuel {g with obj := o.patch skip o.code.length} (tail.drop 1)
        let g := if g.returned then exitJump g else g
        let o := if jumped then g.obj else g.obj.patch finish g.obj.code.length
        return ({g with obj := o},tail)
      return ({g with obj := g.obj.patch skip g.obj.code.length},tail)
    if head == "while" || head == "for" then
      let (headTokens,body) := cutGroup rest
      let init := if head == "for" then before headTokens ";" else []
      let test := if head == "for" then before (after headTokens ";") ";" else headTokens
      let update := if head == "for" then after (after headTokens ";") ";" else []
      let cur := simple g init
      let top := cur.obj.code.length
      let (o,stop) := if test.isEmpty then (cur.obj,0) else branchFalse cur.vs cur.obj test
      let mut loopState := {cur with obj := o,breaks := [],cont := top}
      if !update.isEmpty then
        let (o,skip) := o.hole
        let updateState := simple {loopState with obj := o,cont := o.code.length} update
        let o := updateState.obj.back top
        loopState := {updateState with obj := o.patch skip o.code.length}
      let (g',tail) := stmtCode fuel loopState body
      let g' := if g'.returned then exitJump g' else g'
      let o := g'.obj.back loopState.cont
      let o := if stop == 0 then o else o.patch stop o.code.length
      let o := g'.breaks.foldl (fun a j => a.patch j a.code.length) o
      return ({g' with obj := o,vs := g.vs,cont := g.cont,breaks := g.breaks},tail)
    return (simple g (before xs ";"),after xs ";")

private def function (o : Obj) (head body : Toks) : Obj := Id.run do
  let decl := before head "("
  let name := decl.getLast?.getD ""
  let info := if decl.contains "static" then 2 else 18
  let p := o.code.length
  let (o,idx) := o.put {name, info, pos := p, sec := 1}
  let args := (split (before (after head "(") ")") ",").filter (· != ["void"])
  let mut space := 0
  let mut saves : Bytes := []
  let mut vs : List Var := []
  for (arg,j) in args.zipIdx do
    if j < 6 then
      saves := saves ++ argStore j
      space := space + 8
      vs := ⟨arg.getLast?.getD "",width arg,space⟩ :: vs
  let mut obj := o.ins ([85,72,137,229,72,129,236] ++ z 4 ++ saves)
  let (g,_) := stmtCode 128 ⟨obj,vs,space,width decl,[],[],0,false⟩ ("{" :: body ++ ["}"])
  obj := g.obj
  if !g.returned && name == "main" then obj := obj.ins (imm 0 0)
  for i in g.exits do obj := obj.patch i obj.code.length
  obj := obj.ins [201,195]
  let code := obj.code.take (p+7) ++ word (align g.space 16) ++ obj.code.drop (p+11)
  let n := code.length-p
  let syms := obj.syms.set idx {obj.syms[idx]! with size := n}
  return ({obj with code,syms} : Obj).frame p n


-- Small AT&T subset for .s/.S units, using the same section and symbol layout.
private def assembly (o : Obj) (u : CUnit) : Obj := Id.run do
  let mut obj := o
  let mut exports := []
  let mut funcs := []
  let mut data := false
  for l in u.lines do
    for line in l.code.splitOn ";" do
      let mut ts := before (lex line) "#"
      if ts[1]? == some ":" then
        let name := ts.headD ""
        let info := (if exports.contains name then 16 else 0) + (if funcs.contains name then 2 else 0)
        obj := (obj.put {name,info,sec := if data then 2 else 1,
                         pos := if data then obj.dat.length else obj.code.length}).1
        ts := ts.drop 2
      if ts.head? == some "." then ts := ts.drop 1
      let cmd := ts.headD ""
      let arg := ts[1]?.getD ""
      match cmd with
      | "global" | "globl" => exports := arg :: exports
      | "type" => if ts.contains "function" then funcs := arg :: funcs
      | "text" => data := false
      | "data" => data := true
      | "call" | "callq" =>
        let (ob,i) := obj.put {name := arg,info := 16}
        obj := ob.ref [232] 4 i
      | _ =>
        let b : Bytes := match cmd with
          | "ret" | "retq" => [195]
          | "nop" => [144]
          | "leave" | "leaveq" => [201]
          | "push" | "pushq" => [85]
          | "pop" | "popq" => [93]
          | "xor" | "xorl" => [49,192]
          | "mov" | "movl" | "movq" =>
            if ts.contains "rsp" then [72,137,229]
            else imm 0 (val (before (lex (String.intercalate "" (ts.drop 1) |>.replace "$" "")) ","))
          | "byte" | "long" | "quad" =>
            let w := if cmd == "byte" then 1 else if cmd == "long" then 4 else 8
            (split (ts.drop 1) ",").flatMap fun x => le w (val x)
          | "string" | "asciz" => strings ts
          | _ => []
        obj := if data then {obj with dat := obj.dat ++ b} else obj.ins b
  return obj

-- STABS: each entry is a string index, type, descriptor and section-relative value.
private def record (o : Obj) (s : String) (ty : Nat) (desc := 0) (v := 0) (sym := 0) : Obj :=
  let off := if s.isEmpty then 0 else o.stabstr.length
  let str := if s.isEmpty then o.stabstr else o.stabstr ++ cstr s
  let row := word off ++ le 2 ty ++ le 2 desc ++ word v
  let refs := if sym == 0 then o.rels else o.rels ++ [⟨7,o.stab.length+8,11,sym,0⟩]
  {o with stab := o.stab ++ row, stabstr := str, rels := refs}

private def builtinStabs : List String :=
  ["int:t1=r1;-2147483648;2147483647;", "char:t2=r2;0;127;",
   "long int:t3=r3;-9223372036854775808;9223372036854775807;",
   "unsigned int:t4=r4;0;037777777777;", "long unsigned int:t5=r5;0;01777777777777777777777;",
   "__int128:t6=r6;0;-1;", "__int128 unsigned:t7=r7;0;-1;",
   "long long int:t8=r8;-9223372036854775808;9223372036854775807;",
   "long long unsigned int:t9=r9;0;01777777777777777777777;",
   "short int:t10=r10;-32768;32767;", "short unsigned int:t11=r11;0;65535;",
   "signed char:t12=r12;-128;127;", "unsigned char:t13=r13;0;255;"] ++
  ([("float",4),("double",8),("long double",16),("_Float32",4),("_Float64",8),("_Float128",16),
    ("_Float32x",8),("_Float64x",16),("_Decimal32",4),("_Decimal64",8),("_Decimal128",16)].zipIdx.map
     fun ((n,w),i) => n ++ ":t" ++ toString (i+14) ++ "=r1;" ++ toString w ++ ";0;") ++
  ["unsigned char:t25=r25;0;255;", "bool:t26=r26;0;255;",
   "long int:t27=r27;-9223372036854775808;9223372036854775807;",
   "long unsigned int:t28=r28;0;01777777777777777777777;", "void:t29=29"]

private def startStabs (o : Obj) (file : String) : Obj := Id.run do
  let (o,_) := o.put {name := "$a",sec := 1}
  let (o,i) := o.put {info := 3, sec := 1}
  let mut r := {o with sectionIdx := i, lastLine := 0}
  if o.stab.isEmpty then r := record r "" 0
  r := record r "/work/" 100 0 0 i
  r := record r file 100 0 0 i
  for desc in builtinStabs do r := record r desc 128
  r := record r "<command line>" 130
  r := record r ":T31=u8overflow_offset:4,0,32;overflow_arg_area:32=33=*2,0,64;;" 128
  r := record r ":T30=s24gp_offset:4,0,32;fp_offset:4,32,32;:31,64,64;reg_save_area:34=35=*2,128,64;;" 128
  r := record r "__builtin_va_list:t36=37=ar1;0;0;30" 128
  return record r "" 162

private def stabTy (xs : Toks) : String :=
  let u := xs.contains "unsigned"
  let ty := if xs.contains "char" then (if u then "13" else "2")
    else if xs.contains "long" then (if u then "5" else "3")
    else if xs.contains "short" then (if u then "11" else "10")
    else if xs.contains "float" then "14" else if xs.contains "double" then "15"
    else if xs.contains "void" then "29" else if u then "4" else "1"
  (if xs.count "*" >= 2 then "38=39=*40=*" else if xs.contains "*" then "38=39=*" else "") ++ ty

private def functionStabs (o : Obj) (u : CUnit) (head body : Toks) : Obj := Id.run do
  let decl := before head "("
  let name := decl.getLast?.getD ""
  let some sym := o.find name | return o
  let args := (split (before (after head "(") ")") ",").filter (· != ["void"])
  let prologue := 11+4*(min 6 args.length)
  let mut r := o
  let ls := (u.lines.dropWhile (fun l => !(lex l.code).contains name)).dropWhile (!·.code.contains '{')
  let start := (ls.head?.map (·.line)).getD 1
  if o.lastLine == 0 then r := record r u.name 132 0 0 o.sectionIdx
  r := record r (name ++ (if sym.info == 2 then ":f" else ":F") ++ stabTy decl) 36 start 0 sym.idx
  let mut atLine := o.lastLine
  let mut off := 0
  for l in ls do
    if l.line != atLine then
      atLine := l.line
      let pos := if l.line != start && (trim l.code).startsWith "}" then sym.size-1 else off
      r := record r "" 68 atLine pos
    if l.code.contains '}' then break
    off := if off == 0 then prologue else off+8
  for (arg,j) in args.zipIdx do
    r := record r (arg.getLast?.getD "" ++ ":p" ++ stabTy arg) 160 0 (4294967296-8*(j+1))
  r := record r "" 192
  let mut localSize := args.length*8
  for stmt in split body ";" do
    if types.contains (stmt.headD "") then
      let left := before stmt "="
      let w := width left
      localSize := align (localSize+w) w
      r := record r (left.getLast?.getD "" ++ ":" ++ stabTy left) 128 0 (4294967296-localSize)
  r := record r "" 192 0 prologue
  r := record r "" 224 0 (sym.size-2)
  return {record r "" 224 0 sym.size with lastLine := atLine}

-- Merge a relocatable input by reindexing its symbols and relocation targets.
private def loadObject (o : Obj) (t : Tiny.Native.Table) : Obj := Id.run do
  let mut obj := o
  let mut offsets : List (Nat × Nat) := []
  for i in [:t.count] do
    let s := t.sectionId i
    let (pos,old) := match s with
      | 1 => (obj.code.length,obj.code)
      | 2 => (obj.dat.length,obj.dat)
      | 3 => (obj.ro.length,obj.ro)
      | 4 => (obj.bss,[])
      | 7 => (obj.frames.length,obj.frames)
      | _ => (0,[])
    if s == 0 then continue
    let base := align pos (max 1 (min 4096 (t.get i 48 8)))
    offsets := (i,base) :: offsets
    let add := fun (_ : Unit) => old ++ z (base-pos) ++ t.contents i
    obj := match s with
      | 1 => {obj with code := add ()}
      | 2 => {obj with dat := add ()}
      | 3 => {obj with ro := add ()}
      | 4 => {obj with bss := base+t.size i}
      | _ => {obj with frames := add ()}
  let st := t.find ".symtab"
  let strings := t.get st 40
  let mut ids := #[0]
  for p in (Tiny.Native.records t st).drop 1 do
    let rd := fun off size => Tiny.Archive.word t.buf (p+off) size
    let name := Tiny.Native.getName t strings (rd 0 4)
    let sec := rd 6 2
    let (next,j) := obj.put {name,info := rd 4 2,sec := t.sectionId sec,
                              pos := rd 8 8 + (offsets.lookup sec).getD 0,size := rd 16 8}
    obj := next
    ids := ids.push j
  for i in [:t.count] do
    if t.get i 4 != 4 then continue
    let tgt := t.get i 44
    let sec := t.sectionId tgt
    if sec == 0 then continue
    for p in Tiny.Native.records t i do
      let rd := fun off size => Tiny.Archive.word t.buf (p+off) size
      let idx := ids[rd 12 4]?.getD 0
      let pos := rd 0 8 + (offsets.lookup tgt).getD 0
      obj := {obj with rels := obj.rels ++ [⟨sec,pos,rd 8 4,idx,rd 16 8⟩]}
  return obj

private def loadBinary (o : Obj) (u : CUnit) : Obj := Id.run do
  if let some t := Tiny.Native.table u.native then return loadObject o t
  let some members := Tiny.Archive.members? u.native | return o
  let mut obj := o
  for (_,payload) in members do
    let some exports := Tiny.Archive.objectSymbols? payload | continue
    let unresolved := (obj.syms.filter (fun s => s.sec == 0 && s.info >= 16)).map (fun s => bytes s.name)
    if !u.flags.contains "-Wl,--whole-archive" && !exports.any (unresolved.contains ·) then continue
    if let some t := Tiny.Native.table payload then obj := loadObject obj t
  return obj

private def unit (o : Obj) (u : CUnit) : Obj := Id.run do
  if !u.native.isEmpty then return loadBinary o u
  let (o,_) := o.put {name := u.name, info := 4, sec := 65521}
  let mut obj := {o with first := o.syms.length, serial := 3, protos := [],
                         common := u.flags.contains "-fcommon"}
  if obj.debugInfo then obj := startStabs obj u.name
  if u.name.toLower.endsWith ".s" || u.flags.contains "assembler" then
    return assembly obj u
  let src := String.intercalate "\n" <| u.lines.filterMap fun l =>
    if (trim l.code).startsWith "#" then none else some l.code
  for item in split (lex src) ";" true do
    if item.contains "typedef" || item.contains "_Static_assert" then continue
    let head := before item "{"
    if head.contains "(" && !head.contains "=" then
      let name := (before head "(").getLast?.getD ""
      if (after head "(").head? != some ")" && !(head.contains "...") then
        obj := {obj with protos := name :: obj.protos}
      if item.contains "{" then
        let body := (after item "{").dropLast
        obj := function obj head body
        if obj.debugInfo then obj := functionStabs obj u head body
    else if !(["struct","union","enum"].contains (item.headD "")) then
      let base := item.takeWhile types.contains
      for sub in split (item.drop base.length) "," do
        let decl := base ++ sub
        obj := global obj decl
        if obj.debugInfo then
          let name := (before (before decl "=") "[").getLast?.getD ""
          if let some sym := obj.find name then
            let st := sym.info < 16
            obj := record obj (name ++ (if st then ":S" else ":G") ++ stabTy (before decl "="))
                (if st then 38 else 32) 0 0 (if st then sym.idx else 0)
  if obj.debugInfo then obj := record obj "" 100 0 obj.code.length obj.sectionIdx
  return {obj with frames := obj.frames ++ z 4}

def emit (units : List CUnit) : Bytes :=
  let unwind := !units.any fun u => u.flags.contains "-fno-asynchronous-unwind-tables"
  let debugInfo := units.any fun u => u.flags.any (·.startsWith "-g") || u.flags.contains "-b"
  elf (units.foldl unit {unwind,debugInfo})

structure Image where
  text : Bytes
  data : Bytes
  ro : Bytes
  bss : Nat
  exports : List (String × Nat)
  unresolved : List String
  symbols : List (String × Nat × Nat × Nat × Nat)
  frames : Bytes
  fdes : List Nat

def image (units : List CUnit) : Image :=
  let o := units.foldl unit {}
  let globals := o.syms.filter (·.info >= 16)
  ⟨o.code, o.dat, o.ro, o.bss, (globals.filter (·.sec != 0)).map (fun s => (s.name,s.pos)),
   (globals.filter (·.sec == 0)).map (·.name),
   (globals.filter (·.sec != 0)).map (fun s => (s.name,s.info,s.sec,s.pos,s.size)),
   o.frames, (o.rels.filter (·.sec == 7)).map (·.pos)⟩

end Tiny.Object

