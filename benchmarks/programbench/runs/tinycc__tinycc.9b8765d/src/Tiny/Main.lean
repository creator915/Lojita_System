import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
import Tiny.Types
import Tiny.Options
import Tiny.Lex
import Tiny.Macros
import Tiny.Source
import Tiny.Preprocess
import Tiny.Object
import Tiny.Diagnostics
import Tiny.Archive
import Tiny.Native
import Tiny.Executable
import Tiny.Link
import Tiny.Runtime
namespace Tiny.Main
open LojitaCtx.Posix LojitaCtx.Oracle Tiny.Types Tiny.Options Tiny.Runtime Tiny.Source Tiny.Preprocess Tiny.Link

structure Driver where
  o : Opt
  todo : List (String × String)
  r : Result
  us : List CUnit := []
  deps : List String := []
  pp : String := ""

inductive Job where
  | cli (args : List String) (lists : Inputs) (epoch : Nat) (env : List (String × String))
  | archive (o : Opt) (names : List String) (inputs : Inputs)
  | files (d : Driver)
  | searchLib (d : Driver) (name : String) (paths : List String)
  | preprocess (d : Driver) (name src : String) (s : State)
  | stop (r : Result)

def kind (lang name : String) : String :=
  if lang != "" then lang else
  let n := baseName name
  if !n.contains '.' then "c" else
  match (n.splitOn ".").getLast?.getD "" with
  | "h" | "i" | "c" | "" => "c"
  | "s" | "S" => "a"
  | _ => "b"

def init (o : Opt) : RequestIO Job :=
  if o.done then .finish o.res
  else if o.mode == "-ar" then .more (.archive o o.ar [])
  else .more (.files {o, todo := o.files, r := o.res.join (beginFiles o)})

def conclude (d : Driver) : Result := Id.run do
  let o := d.o
  let r := d.r
  if o.pp then
    if o.has "-bench" then return r
    if o.output.isEmpty || o.output == "-" then return r.join {out := d.pp}
    return r.join {files := [⟨o.output,bytes d.pp,420⟩]}
  if r.rc != 0 then return r
  if o.depOnly then
    let target := outputName o ((d.us.head?.map (·.name)).getD "-")
    let deps := dependency o target d.deps
    if r.err.isEmpty && (o.depFile == "" || o.depFile == "-") then return deps
    return r.join deps
  if o.compile then return r
  if o.mode == "-r" then
    let target := outputName o ""
    return (r.join (save o target (Tiny.Object.emit d.us))).join (dependency o target d.deps)
  return r.join (link o d.us)

def readInput (d : Driver) (lang name : String) (data : Option Bytes) : Job := Id.run do
  let o := d.o
  let mut r := d.r
  if o.v == 1 then r := r.join {out := "-> " ++ name ++ "\n"}
  let some bs := data |
    if o.v >= 3 then r := r.join {out := "nf " ++ name ++ "\n"}
    return .stop (conclude {d with r := r.join (fail ("file '" ++ name ++ "' not found")), pp := d.pp ++ "\n"})
  r := r.join (verbose o [if name == "-" then "<stdin>" else name])
  if lang == "b" then
    if (Tiny.Native.table bs).isSome || bs.take 8 == bytes "!<arch>\n" then
      let u : CUnit := {name, flags := o.flags, lines := [], native := bs}
      if o.mode == "-c" && !o.depOnly then
        let target := outputName o name
        r := (r.join (save o target (Tiny.Object.emit [u]))).join (dependency o target [])
      return .files {d with r,us := d.us ++ [u]}
    return .stop (r.join (fail (name ++ ": unrecognized file type")))
  let src := str bs
  let asm := lang == "a"
  let mut s := start o name src asm
  if asm && name.endsWith ".s" then
    s := {s with top := frame name src, outer := [], pp := []}
    s := s.marker name 1
  return .preprocess {d with r} name src s

def checkAsm (ls : List Loc) (eof : Nat) : Result := Id.run do
  let ops := ("ret retq nop mov movl movq movw movb movabs movabsq lea leaq leal push pop pushq popq leave leaveq " ++
    "add sub xor or and not neg cmp test mul imul div idiv sar sal shr shl rol ror call callq jmp jmpq int " ++
    "syscall hlt cld std inc dec xchg rep repz repnz stosb movsb cdq cltq cqo ud2 endbr64").splitOn " "
  let directives := (".globl .global .local .hidden .weak .type .size .section .previous .text .data .bss " ++
    ".byte .short .word .long .quad .int .align .balign .p2align .byte .string .asciz .ascii .zero .space " ++
    ".skip .fill .comm .lcomm .file .ident .set .equ .code16 .code32 .code64 .org").splitOn " "
  for l in ls do
    for line in l.code.splitOn ";" do
      let cmd := (trim line).toList.takeWhile (!·.isWhitespace) |> String.ofList
      if cmd.isEmpty || cmd.endsWith ":" || line.contains '=' || cmd.startsWith "#" then continue
      let base := (cmd.dropEnd 1).toString
      if ops.contains cmd || directives.contains cmd || ops.contains base ||
         ["j","set","cmov","movs","movz","f","v",".cfi"].any (cmd.startsWith ·) then continue
      let loc := if l.line > eof then {l with line := l.line-1} else l
      return {rc := 1,err := loc.msg ("error: unknown opcode '" ++ cmd ++ "'")}
  return {}

def compileUnit (d : Driver) (name src : String) (s : State) : Job := Id.run do
  let o := d.o
  let mut r := d.r.join s.result
  let pp := d.pp ++ String.join s.pp.reverse
  if r.rc != 0 && s.testName.isEmpty then return .stop (conclude {d with r,pp})
  let flags := if s.asm then "assembler" :: o.flags else o.flags
  let allLines := s.source.reverse
  let userLines := allLines.filter (fun l => !l.file.startsWith "/usr/include/")
  let u : CUnit := ⟨name,userLines,flags,[]⟩
  if !o.pp && s.asm && r.rc == 0 then r := r.join (checkAsm userLines s.top.eof)
  if !o.pp && !s.asm && r.rc == 0 then
    let eof := s.top.loc (s.top.eof+1)
    let check := Tiny.Diagnostics.check {u with lines := u.lines ++ [eof]}
    if allLines.length == userLines.length then r := r.join check
    else if let some l := allLines.find? (fun l => l.code.contains "_Complex") then
      r := r.join {rc := 1, err := l.msg "error: _Complex is not yet supported"}
    else if check.rc == 0 && !check.err.contains "implicit declaration" then r := r.join check
  if !s.testName.isEmpty && s.testIter < 1000 then
    if o.mode == "-run" && r.rc == 0 then r := r.join (link o [u])
    let input := if name == "-" then "" else src
    let again := {start o name input s.asm with testIter := s.testIter+1,cache := s.cache}
    return .preprocess {d with pp,r := {r with rc := 0}} name input again
  if o.mode == "-run" && o.has "-dt" then return .stop r
  if r.rc != 0 then return .stop r
  if !o.pp && o.mode != "-c" && !d.us.isEmpty then
    let defs := fun (xs : List CUnit) => ((Tiny.Object.image xs).symbols.filter
      (fun (_,_,sec,_,_) => sec != 4 && sec != 65522)).map Prod.fst
    let old := defs d.us
    if let some dup := (defs [u]).find? (old.contains ·) then
      return .stop (r.join {rc := 1, err := (s.top.loc (s.top.eof+1)).msg ("error: '" ++ dup ++ "' defined twice")})
  if o.compile && !o.depOnly then
    let target := outputName o name
    r := (r.join (save o target (Tiny.Object.emit [u]))).join (dependency o target s.deps)
  if o.pp || o.compile then r := r.join (bench o u src)
  return .files {d with r, us := d.us ++ [u], deps := (d.deps ++ s.deps).eraseDups, pp}

def tick : Job → RequestIO Job
  | .stop r => .finish r
  | .cli args lists epoch env =>
    let (o,n) := parse args lists env
    match n with
    | some name => .load name fun
      | none => .stop (fail ("listfile '" ++ name ++ "' not found"))
      | some bs => .cli args ((name,bs) :: lists) epoch env
    | none => init {o with epoch}
  | .archive o [] inputs => .finish (o.res.join (Tiny.Archive.run o.ar inputs))
  | .archive o (n::ns) inputs =>
    if n == "-" || n.startsWith "-" then .more (.archive o ns inputs)
    else .load n fun b => .archive o ns (match b with | some bs => (n,bs) :: inputs | none => inputs)
  | .searchLib d name [] =>
    let r := d.r.join (library d.o name)
    if r.rc != 0 then .finish r else .more (.files {d with r})
  | .searchLib d name (f::fs) =>
    .load f fun
      | none => .searchLib d name fs
      | some bs => if d.o.pp then .files d else readInput d "b" f (some bs)
  | .files d =>
    match d.todo with
    | [] => .finish (conclude d)
    | (t,name)::rest =>
      let lang := kind t name
      let d := {d with todo := rest}
      if lang == "lib" then
        let exact := name.startsWith ":"
        let name := (name.dropPrefix ":").toString
        let paths := d.o.libs.flatMap fun dir =>
          let base := (if dir.isEmpty then "." else dir) ++ "/"
          let stem := base ++ "lib" ++ name
          if exact then [base ++ name] else if d.o.has "-static" then [stem ++ ".a"]
          else [stem ++ ".so",stem ++ ".a"]
        .more (.searchLib d name paths)
      else if lang == "b" && d.o.pp then .more (.files d)
      else .load name (readInput d lang name)
  | .preprocess d name src s =>
    let (s,path) := advance s
    match path with
    | none => if finished s then .more (compileUnit d name src s)
              else .more (.preprocess d name src s)
    | some f => .load f fun b => .preprocess d name src (feed s f (b.map str))

def app := (PosixMachine.ofFree startup).bind fun (args, epoch, env) =>
  (drive (.cli args [] epoch env) tick).bind flush

end Tiny.Main
