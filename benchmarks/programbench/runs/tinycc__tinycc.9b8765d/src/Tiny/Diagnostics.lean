import Tiny.Types
import LojitaCtx.Posix.Types
namespace Tiny.Diagnostics
open Tiny.Types LojitaCtx.Posix

structure Tok where
  s : String
  loc : Loc
  deriving Inhabited

def firstCh (s : String) : Char := s.toList.headD ' '
def ident (c : Char) : Bool := c.isAlpha || c == '_' || c == '$' || c.toNat ≥ 128
def word (s : String) := ident (firstCh s) && !s.startsWith "missing terminating "

def punct (s : String) : Bool :=
  ["++","--","->","==","!=","<=",">=","&&","||","<<",">>","+=","-=","*=","/=","%=",
   "&=","|=","^=","<<=",">>=","..."].contains s

-- Comments and escapes are handled before forming composite operators.
def lex (u : CUnit) : Array Tok := Id.run do
  let mut a : Array Tok := #[]
  let mut comment := false
  for l in u.lines do
    let mut cs := l.code.toList
    for _ in [:cs.length] do
      let c :: rest := cs | break
      cs := rest
      let d := rest.headD ' '
      if comment then
        if c == '*' && d == '/' then
          comment := false
          cs := rest.drop 1
        continue
      if c.isWhitespace then continue
      if c == '/' && d == '/' then break
      if c == '/' && d == '*' then
        comment := true
        cs := rest.drop 1
        continue
      let mut t := [c]
      if c == '"' || c == '\'' then
        let mut esc := false
        let mut closed := false
        for x in rest do
          t := x :: t
          cs := cs.drop 1
          if !esc && x == c then
            closed := true
            break
          esc := !esc && x == '\\'
        if !closed then
          a := a.push ⟨"missing terminating " ++ String.singleton c ++ " character", l⟩
          break
      else if ident c || c.isDigit || (c == '.' && d.isDigit) then
        let num := !ident c
        for x in rest do
          if !(ident x || x.isDigit || (num && (x == '.' ||
            ((x == '-' || x == '+') && ['p','P','e','E'].contains (t.headD ' '))))) then break
          cs := cs.drop 1
          t := x :: t
      else if punct (String.ofList [c,d, (rest.drop 1).headD ' ']) then
        t := [(rest.drop 1).headD ' ',d,c]
        cs := rest.drop 2
      else if punct (String.ofList [c,d]) then
        t := [d,c]
        cs := rest.drop 1
      a := a.push ⟨String.ofList t.reverse,l⟩
  return a

-- A '?' base leaves extensions and opaque types unchecked rather than guessing.
structure Ty where
  base : String := "?"
  ptr : Nat := 0
  fn : Bool := false
  lo : Nat := 0
  hi : Option Nat := none
  alias : Bool := false
  readOnly : Bool := false
  value : Option Int := none
  deriving Inhabited

def integer : Ty := { base := "int" }
def unknown : Ty := {}
def Ty.addr (t : Ty) : Bool := t.ptr > 0 || t.fn
def Ty.deref (t : Ty) : Ty :=
  if t.ptr == 0 then unknown else { t with ptr := t.ptr - 1, value := none }
def Ty.ref (t : Ty) : Ty := { t with ptr := t.ptr + 1, value := none }

structure Sym where
  name : String
  ty : Ty
  depth : Nat
  defined : Bool := false

structure Ctx where
  ts : Array Tok
  flags : List String
  eof : Tok
  pos : Nat := 0
  syms : List Sym := []
  depth : Nat := 0
  ret : Ty := {}
  jumps : List String := []
  labels : List String := []
  loops : Nat := 0
  switches : Nat := 0
  res : Result := {}
  fatal : Bool := false

abbrev P := StateM Ctx
def peek (n : Nat := 0) : P Tok := do
  let c ← get
  return c.ts[c.pos+n]?.getD c.eof
def cur : P String := do return (← peek).s
def nextS : P String := do return (← peek 1).s
def doneP : P Bool := do
  let c ← get
  return c.fatal || c.pos ≥ c.ts.size
def bound : P Nat := do
  let c ← get
  return c.ts.size - c.pos + 1
def bump : P Unit := modify fun c => { c with pos := c.pos+1 }
def eat (s : String) : P Bool := do
  if (← cur) != s then return false
  bump
  return true

def emit (l : Loc) (msg : String) (warn := false) (kind := "") : P Unit := do
  let c ← get
  if c.fatal then return
  let mut enabled := true
  let mut asErr := !warn
  if warn then
    if c.flags.contains "-w" then return
    let mut specific : Option Bool := none
    for f in c.flags do
      if f == "-Werror" then asErr := true
      if f == "-Wno-error" then asErr := false
      if kind != "" then
        if f == "-Wno-" ++ kind then enabled := false
        if f == "-W" ++ kind || (f == "-Wall" && kind == "implicit-function-declaration") then
          enabled := true
        if f == "-Werror=" ++ kind then
          specific := some true
          enabled := true
        if f == "-Wno-error=" ++ kind then specific := some false
    asErr := specific.getD asErr
  if enabled then
    let s := l.msg ((if asErr then "error: " else "warning: ") ++ msg)
    set { c with fatal := !warn, res := {err := c.res.err ++ s, rc := if asErr then 1 else c.res.rc} }

def err (s : String) : P Unit := do
  let t ← peek
  emit t.loc (if t.s.startsWith "missing terminating " then t.s else s)
def expect (s : String) : P Unit := do
  unless ← eat s do err ("'" ++ s ++ "' expected (got '" ++ (← cur) ++ "')")
def exprErr : P Unit := do err ("expression expected before '" ++ (← cur) ++ "'")

def look (s : String) : P (Option Sym) := do
  return (← get).syms.find? (·.name == s)

def enter : P Unit := modify fun c => { c with depth := c.depth+1 }
def leave : P Unit := modify fun c =>
  { c with depth := c.depth-1, syms := c.syms.filter (·.depth < c.depth) }

def add (n : String) (t : Ty) (defined := false) (root := false) : P Unit := do
  if n == "" then return
  modify fun c => { c with syms := ⟨n,t,if root then 0 else c.depth,defined⟩ :: c.syms }

def opens (s : String) := ["(","[","{"].contains s
def closes (s : String) := [")","]","}"].contains s

-- Balanced skipping for compiler extensions and opaque aggregate bodies.
def group : P Unit := do
  let mut depth := 0
  for _ in [:(← bound)] do
    if ← doneP then break
    let s ← cur
    if opens s then depth := depth + 1
    if closes s then depth := depth - 1
    bump
    if depth == 0 then break

def attr (s : String) :=
  ["__attribute__","__attribute","__declspec","__asm__","__asm","asm","_Alignas","alignas"].contains s
def quali (s : String) :=
  ["static","extern","inline","register","volatile","restrict","auto","const","_Noreturn",
   "_Thread_local","_Atomic","__thread","__inline","__inline__","__const","__const__",
   "__volatile__","__volatile","__restrict","__restrict__","__extension__","__stdcall",
   "__cdecl","__fastcall","__signed__","_Complex","__complex__"].contains s
def builtin (s : String) :=
  ["void","char","short","int","long","signed","unsigned","float","double","_Bool","__int128",
   "__builtin_va_list","__auto_type","_Float128","__float128"].contains s
def aggregate (s : String) := ["enum","struct","union"].contains s
def typeOfOp (s : String) := ["typeof","__typeof__","__typeof","typeof_unqual"].contains s

def typeStart (s : String) : P Bool := do
  if builtin s || aggregate s || typeOfOp s || quali s || s == "typedef" || attr s then return true
  return ((← look s).map (·.ty.alias)).getD false

def attributes : P Unit := do
  for _ in [:(← bound)] do
    if !attr (← cur) then break
    bump
    if quali (← cur) then bump
    if (← cur) == "(" then group

structure Specs where
  t : Ty := {}
  td : Bool := false
  ext : Bool := false
  seen : Bool := false

def specs : P Specs := do
  let mut b : Specs := {}
  let mut base := ""
  for _ in [:(← bound)] do
    let s ← cur
    if s == "typedef" then b := { b with td := true }
    else if s == "_Atomic" && (← nextS) == "(" then
      bump
      group
      base := "?"
      continue
    else if quali s then b := { b with ext := b.ext || s == "extern", t := {b.t with readOnly := b.t.readOnly || s == "const"} }
    else if attr s then
      attributes
      continue
    else if aggregate s then
      bump
      attributes
      let tag ← cur
      base := s
      if word tag then
        base := s ++ " " ++ tag
        bump
        attributes
      if (← cur) == "{" then
        if s == "enum" then
          bump
          let mut name := true
          for _ in [:(← bound)] do
            if (← doneP) || (← eat "}") then break
            let k ← cur
            if name && word k then add k integer
            name := k == ","
            if opens k then group else bump
        else group
      continue
    else if typeOfOp s then
      bump
      if (← cur) == "(" then group
      base := "?"
      continue
    else if builtin s then
      if s == "unsigned" || s == "signed" || s == "int" then
        if base == "" then base := "int"
      else if s == "long" && base == "long" then base := "long long"
      else base := s
    else
      if base != "" then break
      let some a ← look s | break
      if !a.ty.alias then break
      b := { b with t := {a.ty with alias := false} }
      base := a.ty.base
    bump
  return { b with seen := base != "", t := { b.t with base := if base == "" then "int" else base } }

def stars (t : Ty) : P Ty := do
  let mut r := t
  for _ in [:(← bound)] do
    if ← eat "*" then r := r.ref
    else if quali (← cur) then bump
    else if attr (← cur) then attributes
    else break
  return r

def conversion (l : Loc) (lhs rhs : Ty) : P Unit := do
  if lhs.base == "?" || rhs.base == "?" || (lhs.base == "void" && !lhs.addr) then return
  if lhs.ptr > 0 && rhs.ptr > 0 && rhs.readOnly && !lhs.readOnly then
    emit l "assignment discards qualifiers from pointer target type" true "discarded-qualifiers"
  if lhs.addr && !rhs.addr && rhs.value != some 0 && ["int","char","short","_Bool"].contains rhs.base then
    emit l "assignment makes pointer from integer without a cast" true "int-conversion"
  if !lhs.addr && rhs.addr && ["int","char","short"].contains lhs.base then
    emit l "assignment makes integer from pointer without a cast" true "int-conversion"
    emit l "cast between pointer and integer of different size" true "pointer-to-int-cast"

def prec (s : String) : Nat :=
  if s == "," then 1
  else if ["=","+=","-=","*=","/=","%=","&=","|=","^=","<<=",">>="].contains s then 2
  else if s == "?" then 3
  else if s == "||" then 4
  else if s == "&&" then 5
  else if s == "|" then 6
  else if s == "^" then 7
  else if s == "&" then 8
  else if s == "==" || s == "!=" then 9
  else if ["<",">","<=",">="].contains s then 10
  else if s == "<<" || s == ">>" then 11
  else if s == "+" || s == "-" then 12
  else if s == "*" || s == "/" || s == "%" then 13
  else 0

def bit (b : Bool) : Int := if b then 1 else 0
def calculate (a b : Int) : String → Option Int
  | "+" => some (a+b)
  | "-" => some (a-b)
  | "*" => some (a*b)
  | "/" => if b == 0 then none else some (a.tdiv b)
  | "%" => if b == 0 then none else some (a.tmod b)
  | "==" => some (bit (a == b))
  | "!=" => some (bit (a != b))
  | "<" => some (bit (a < b))
  | ">" => some (bit (a > b))
  | "<=" => some (bit (a ≤ b))
  | ">=" => some (bit (a ≥ b))
  | "&&" => some (bit (a != 0 && b != 0))
  | "||" => some (bit (a != 0 || b != 0))
  | _ => none

def binary (a b : Ty) (s : String) : Ty := Id.run do
  if s == "," then return b
  if prec s == 2 then return a
  if s == "+" && b.addr then return b
  if (s == "+" || s == "-") && a.addr && !b.addr then return a
  if a.base == "?" || b.base == "?" then return unknown
  let v := do calculate (← a.value) (← b.value) s
  return {integer with value := v}

-- Only fold unambiguous integer literals. In particular a hexadecimal
-- prefix is not evidence of a null pointer or a failed assertion.
def literal (s : String) : Option Int := do
  let hex := s.startsWith "0x" || s.startsWith "0X"
  let bin := s.startsWith "0b" || s.startsWith "0B"
  let radix := if hex then 16 else if bin then 2 else if s.startsWith "0" then 8 else 10
  let chars := (s.toList.drop (if hex || bin then 2 else 0)).takeWhile
    (fun c => !['u','U','l','L'].contains c)
  if chars.isEmpty then return ← none
  let mut n := 0
  for c in chars do
    let d := if c.isDigit then c.toNat - '0'.toNat
      else if c.isAlpha then c.toLower.toNat - 'a'.toNat + 10 else 16
    if d ≥ radix then return ← none
    n := n * radix + d
  return Int.ofNat n

def checkEscape (tok : Tok) : P Unit := do
  if tok.s == "''" then emit tok.loc "empty character constant"
  let mut slash := false
  for c in tok.s.toList do
    if slash then
      if !"\\'\"?abefnrtv01234567xuU".contains c then
        emit tok.loc ("unknown escape sequence: '\\" ++ String.singleton c ++ "'") true
      slash := false
    else slash := c == '\\'

def numberProblem (s : String) : String := Id.run do
  let x := s.toLower
  if x == "0x" || x == "0b" then return ""
  if (x.startsWith "0x" || x.startsWith "0b") && !(x.contains 'p' || x.contains '.') then
    return if (literal s).isSome then "" else "invalid number"
  if x.contains 'e' && (x.endsWith "e" || x.endsWith "e+" || x.endsWith "e-") then return "exponent digits expected"
  if x.contains '.' || x.contains 'e' || x.startsWith "0x" then return ""
  if x.startsWith "0" && (x.contains '8' || x.contains '9') then return "invalid digit"
  if (literal s).isNone then return "invalid number"
  return ""

def special (s : String) :=
  s.startsWith "__builtin_" || ["__alignof__","__alignof","_Alignof","alignof","_Generic",
    "__offsetof__","__va_arg","__va_start","__va_copy","__va_end"].contains s

def resolveId (id : Tok) : P Ty := do
  let s := id.s
  if let some a ← look s then return a.ty
  if ["__func__","__FUNCTION__","__PRETTY_FUNCTION__"].contains s then
    return { base := "char", ptr := 1 }
  if (← cur) == "(" then
    emit id.loc ("implicit declaration of function '" ++ s ++ "'") true "implicit-function-declaration"
    let f : Ty := { fn := true }
    add s f false true
    return f
  emit id.loc ("'" ++ s ++ "' undeclared")
  return unknown

def arity (t : Ty) (n : Nat) : P Unit := do
  if !t.fn then return
  if n < t.lo then err "too few arguments to function"
  if let some hi := t.hi then
    if n > hi then err "too many arguments to function"

def castType : P Ty := do
  let b ← specs
  let t ← stars b.t
  for _ in [:(← bound)] do
    if opens (← cur) then group else break
  expect ")"
  return t

-- Precedence climbing. The budget counts nesting, not the length of a statement.
def expr : Nat → Nat → P Ty
  | 0, _ => do
    if opens (← cur) then group else bump
    return unknown
  | fuel+1, minPrec => do
    let a ← peek
    let s := a.s
    let mut t := unknown
    if s == "(" then
      bump
      if (← cur) == "{" then
        group
        expect ")"
      else if ← typeStart (← cur) then
        t ← castType
        if (← cur) == "{" then group
        else
          let arg ← expr fuel 14
          t := {t with value := arg.value}
      else
        t ← expr fuel 1
        expect ")"
    else if s == "sizeof" then
      bump
      if (← cur) == "(" && (← typeStart (← nextS)) then
        bump
        let _ ← castType
        if (← cur) == "{" then group
      else
        let _ ← expr fuel 14
      t := {base := "long"}
    else if special s then
      bump
      if (← cur) == "(" then group
    else if s == "&&" && word (← nextS) then
      bump
      bump
    else if ["++","--","!","~","+","-","*","&","__extension__","__real__","__imag__"].contains s then
      bump
      let v ← expr fuel 14
      t := match s with
        | "*" => v.deref
        | "&" => v.ref
        | "-" => { v with value := v.value.map (fun x => -x) }
        | "!" => { integer with value := v.value.map (fun x => bit (x == 0)) }
        | "~" => integer
        | _ => v
    else if firstCh s == '"' || (["L","u8","u","U"].contains s && firstCh (← nextS) == '"') then
      for _ in [:(← bound)] do
        if ["L","u8","u","U"].contains (← cur) && firstCh (← nextS) == '"' then bump
        if firstCh (← cur) != '"' then break
        checkEscape (← peek)
        bump
      t := {base := "char", ptr := 1, readOnly := (← get).flags.contains "-Wwrite-strings"}
    else if firstCh s == '\'' || (["L","u","U"].contains s && firstCh (← nextS) == '\'') then
      if firstCh s != '\'' then bump
      checkEscape (← peek)
      bump
      t := integer
    else if word s then
      bump
      t ← resolveId a
    else if (firstCh s).isDigit || (firstCh s == '.' && s != ".") then
      bump
      let bad := numberProblem s
      if !bad.isEmpty then emit a.loc bad
      t := {integer with value := literal s}
    else
      exprErr
      return unknown
    for _ in [:(← bound)] do
      if ← doneP then break
      let op ← cur
      if op == "(" then
        bump
        let mut argc := 0
        if (← cur) != ")" then
          for _ in [:(← bound)] do
            let _ ← expr fuel 2
            argc := argc+1
            if (← doneP) || !(← eat ",") then break
        arity t argc
        expect ")"
        t := if t.fn then {t with fn := false} else unknown
      else if op == "[" then
        bump
        let _ ← expr fuel 1
        expect "]"
        t := t.deref
      else if op == "." || op == "->" then
        bump
        if !word (← cur) then err "identifier expected"
        bump
        t := unknown
      else if op == "++" || op == "--" then
        if t.readOnly && t.ptr == 0 then emit (← peek).loc "assignment of read-only location" true
        bump
      else
        let p := prec op
        if p < minPrec then break
        bump
        if op == "?" then
          let yes ← if (← cur) == ":" then pure t else expr fuel 1
          expect ":"
          let no ← expr fuel 3
          t := if yes.addr then yes else no
        else
          let b ← expr fuel (if p == 2 then p else p+1)
          if p == 2 && t.readOnly && t.ptr == 0 then emit (← peek).loc "assignment of read-only location" true
          if op == "=" then conversion (← peek).loc t b
          t := binary t b op
    return t

def expression (p := 1) := expr 128 p

structure Decl where
  id : Tok
  t : Ty
  args : List (String × Ty) := []
  function : Bool := false
  oldStyle : Bool := false

def params (d : Decl) : P Decl := do
  bump
  let f := {d.t with fn := true}
  if ← eat ")" then return {d with t := f}
  if (← cur) == "void" && (← nextS) == ")" then
    bump
    bump
    return {d with t := {f with hi := some 0}}
  let mut args := []
  let mut va := false
  let mut old := false
  for _ in [:(← bound)] do
    if ← eat "..." then
      va := true
      break
    let b ← specs
    let mut t ← stars b.t
    let mut name := ""
    if !b.seen then old := true
    if word (← cur) then
      name ← cur
      bump
    else if (← cur) == "(" then
      let i := (← get).pos
      group
      let c ← get
      for j in [i+1:c.pos] do
        let s := (c.ts[j]?.getD c.eof).s
        if word s && !(← typeStart s) then
          name := s
          break
      t := unknown
    else if !b.seen then
      emit (← peek 1).loc "identifier expected"
      break
    for _ in [:(← bound)] do
      attributes
      if (← cur) == "[" then
        t := t.ref
        group
      else if (← cur) == "(" then
        t := unknown
        group
      else break
    args := (name,t) :: args
    if !(← eat ",") then break
  expect ")"
  let n := args.length
  let t := if old then f else { f with lo := n, hi := if va then none else some n }
  return {d with t, args, oldStyle := old}

def declarator (b : Specs) : P Decl := do
  let mut t ← stars b.t
  let mut nested := 0
  let mut ptr := false
  for _ in [:(← bound)] do
    if !(← eat "(") then break
    nested := nested + 1
    let after ← stars t
    ptr := ptr || after.ptr != t.ptr
    t := after
  let a ← peek
  if !word a.s then err "identifier expected"
  bump
  let mut d : Decl := { id := a, t }
  for _ in [:(← bound)] do
    attributes
    let s ← cur
    if s == ")" && nested > 0 then
      nested := nested-1
      bump
    else if s == "(" then
      if d.t.fn then group
      else
        d ← params {d with function := !ptr || nested > 0}
        if !d.function then d := {d with t := unknown}
    else if s == "[" then
      bump
      if (← cur) != "]" then
        if (← cur) == "*" && (← nextS) == "]" then bump
        else
          let n ← expression
          if n.value.getD 0 < 0 then err "invalid array size"
      expect "]"
      d := {d with t := d.t.ref}
    else break
  return d

def declare (d : Decl) (b : Specs) (defining : Bool) : P Unit := do
  let n := d.id.s
  let t := { d.t with alias := b.td }
  let localVar := (← get).depth > 0 && !b.ext && !d.function && !b.td
  let mut prev := false
  if let some old ← look n then
    if old.depth == (← get).depth && !old.ty.alias && !b.td then
      let a := old.ty
      prev := old.defined
      if a.base != "?" && t.base != "?" &&
          (a.base != t.base || a.ptr != t.ptr || a.fn != t.fn) then
        err ("incompatible types for redefinition of '" ++ n ++ "'")
      else if localVar then err ("redeclaration of '" ++ n ++ "'")
      else if prev && defining then err ("redefinition of '" ++ n ++ "'")
  add n t (prev || defining)

def declaration : P (Option Decl) := do
  let b ← specs
  if ← eat ";" then return none
  for _ in [:(← bound)] do
    let d ← declarator b
    if (← get).fatal then return none
    if !b.seen && !d.function then emit (← peek).loc "type defaults to int" true "implicit-int"
    if d.function && d.oldStyle && (← get).depth == 0 && (← typeStart (← cur)) then
      -- K&R parameter declarations precede the function body.
      for _ in [:(← bound)] do
        if (← doneP) || (← cur) == "{" then break
        if opens (← cur) then group else bump
    let body := d.function && (← cur) == "{"
    let init := (← cur) == "="
    declare d b (body || init)
    if body then return some d
    if init then
      bump
      if (← cur) == "{" then group
      else
        let rhs ← expression 2
        conversion (← peek).loc d.t rhs
    if (← doneP) || !(← eat ",") then break
  expect ";"
  return none

def assertion : P Unit := do
  bump
  expect "("
  let v ← expression 2
  let mut msg := "static assertion failed"
  if ← eat "," then
    let s ← cur
    if firstCh s == '"' then
      msg := String.ofList ((s.toList.drop 1).dropLast)
      bump
  expect ")"
  if v.value == some 0 then err msg
  expect ";"

def asmStmt : P Unit := do
  bump
  for _ in [:(← bound)] do
    if (← cur) == "goto" || quali (← cur) then bump else break
  if (← cur) == "(" then group
  expect ";"

def asmKey (s : String) := ["asm","__asm","__asm__"].contains s

def condExpr : P Unit := do
  expect "("
  let _ ← expression
  expect ")"

def forHead : P Unit := do
  expect "("
  if ← typeStart (← cur) then
    let _ ← declaration
  else
    if (← cur) != ";" then
      let _ ← expression
    expect ";"
  if (← cur) != ";" then
    let _ ← expression
  expect ";"
  if (← cur) != ")" then
    let _ ← expression
  expect ")"

def statement : Nat → P Unit
  | 0 => do
    if opens (← cur) then group else bump
  | fuel+1 => do
    let a ← peek
    let s := a.s
    if s == ";" then bump
    else if s == "{" then
      bump
      enter
      for _ in [:(← bound)] do
        if (← get).fatal then break
        if ← eat "}" then break
        statement fuel
      leave
    else if s == "__extension__" then
      bump
      statement fuel
    else if s == "return" then
      bump
      let t := (← get).ret
      let void := t.base == "void" && !t.addr
      if (← cur) == ";" then
        if !void then emit (← peek).loc "'return' with no value" true "return-type"
      else
        let rhs ← expression
        if void then
          if rhs.base != "void" || rhs.addr then emit (← peek).loc "void function returns a value" true "return-type"
        else conversion (← peek).loc t rhs
      expect ";"
    else if s == "if" then
      bump
      condExpr
      statement fuel
      if ← eat "else" then statement fuel
    else if ["for","while","do","switch"].contains s then
      bump
      enter
      if s == "for" then forHead
      else if s != "do" then condExpr
      let c ← get
      if s == "switch" then set {c with switches := c.switches+1}
      else set {c with loops := c.loops+1}
      statement fuel
      modify fun x => { x with loops := c.loops, switches := c.switches }
      if s == "do" then
        expect "while"
        condExpr
        expect ";"
      leave
    else if s == "break" || s == "continue" then
      let c ← get
      if c.loops == 0 && (s == "continue" || c.switches == 0) then err ("cannot " ++ s)
      bump
      expect ";"
    else if s == "goto" then
      bump
      if ← eat "*" then
        let _ ← expression
      else
        let name ← cur
        modify fun c => {c with jumps := name :: c.jumps}
        bump
      expect ";"
    else if s == "case" then
      bump
      let _ ← expression
      if ← eat "..." then
        let _ ← expression
      expect ":"
    else if word s && (← nextS) == ":" then
      modify fun c => {c with labels := s :: c.labels}
      bump
      bump
    else if s == "_Static_assert" then assertion
    else if asmKey s then asmStmt
    else if ← typeStart s then
      let _ ← declaration
    else
      let _ ← expression
      expect ";"

def unitP : P Result := do
  for _ in [:(← bound)] do
    if ← doneP then break
    let pos := (← get).pos
    let s ← cur
    if s == "_Static_assert" then assertion
    else if asmKey s then asmStmt
    else
      if let some d ← declaration then
        bump
        enter
        modify fun c => {c with ret := {d.t with fn := false}, jumps := [], labels := []}
        for (n,t) in d.args do add n t
        for _ in [:(← bound)] do
          if (← get).fatal then break
          if (← cur) == "}" then
            let c ← get
            if let some label := c.jumps.find? (!c.labels.contains ·) then
              err ("label '" ++ label ++ "' used but not defined")
            bump
            break
          statement 128
        leave
    if (← get).pos == pos then err "identifier expected"
  return (← get).res

def check (u : CUnit) : Result :=
  let ts := lex u
  let eof := (u.lines.getLast?).getD ⟨u.name,1,"",""⟩
  (unitP.run {ts, flags := u.flags, eof := ⟨"<eof>",eof⟩}).1

end Tiny.Diagnostics

