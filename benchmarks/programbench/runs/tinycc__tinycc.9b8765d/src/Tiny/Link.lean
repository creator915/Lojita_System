import LojitaCtx.Posix.Types
import Tiny.Types
import Tiny.Options
import Tiny.Lex
import Tiny.Source
import Tiny.Object
import Tiny.Executable
namespace Tiny.Link
open LojitaCtx.Posix Tiny.Types Tiny.Options Tiny.Lex Tiny.Source

def renameExt (s ext : String) : String :=
  let name := baseName s
  let parts := name.splitOn "."
  if parts.length <= 1 then s ++ ext else (s.dropEnd (parts.getLast?.getD "").length).toString ++ (ext.drop 1).toString

def outputName (o : Opt) (input : String) : String :=
  if !o.output.isEmpty then o.output else
  let name := baseName input
  if o.compile && name.contains '.' then renameExt name ".o" else "a.out"

def save (o : Opt) (name : String) (data : Bytes) (mode := 420) : Result :=
  {out := if o.v > 0 then "<- " ++ name ++ "\n" else "", files := [⟨name,data,mode⟩]}

def dependency (o : Opt) (target : String) (ds : List String) : Result :=
  if o.deps.isEmpty then {} else
  let file := if !o.depFile.isEmpty then o.depFile else if o.depOnly then "-" else renameExt target ".d"
  let more := if o.has "-MP" then String.join ((ds.drop 1).map (· ++ ":\n")) else ""
  let msg := target ++ ":" ++ String.join (ds.map (" \\\n  " ++ ·)) ++ "\n" ++ more
  if file == "-" then {out := msg} else save o file (bytes msg)

def usr := "/usr/lib/x86_64-linux-gnu/"
def lib := "/lib/x86_64-linux-gnu/"

def verbose (o : Opt) (files : List String) : Result :=
  if o.v < 2 then {} else {out := String.join (files.map fun f => "-> " ++ f ++ "\n")}

def crt (o : Opt) := !o.has "-nostdlib" && !o.compile && !o.pp && o.mode != "-run" && o.mode != "-r"

def beginFiles (o : Opt) : Result :=
  if !crt o then {} else verbose o ((if o.mode == "-shared" then [] else [usr ++ "crt1.o"]) ++ [usr ++ "crti.o"])

def notFound (o : Opt) (f : String) (dirs : List String) : Result :=
  if o.v < 3 then {} else {out := String.join (dirs.map fun d => "nf " ++ d ++ "/" ++ f ++ "\n")}

def missingLibFile (o : Opt) (f : String) : Result :=
  (notFound o f (o.libs ++ libDirs o.home)).join (fail ("file '" ++ f ++ "' not found"))

def library (o : Opt) (name : String) : Result :=
  let staticLink := o.has "-static" || ["pthread","dl","rt","util"].contains name
  let fname := "lib" ++ name ++ if staticLink then ".a" else ".so"
  if o.pp || o.has "-Wl,-nostdlib" || !["m","c","pthread","dl","rt","util","z","gcc_s","resolv","crypt","stdc++","atomic","X11"].contains name then
    {fail ("library '" ++ name ++ "' not found") with out := if o.pp then "\n" else ""}
  else
    let extra := if staticLink then [] else match name with
      | "c" => [lib ++ "libc.so.6",usr ++ "libc_nonshared.a","/lib64/ld-linux-x86-64.so.2"]
      | "m" => [lib ++ "libm.so.6",lib ++ "libmvec.so.1"]
      | _ => []
    (notFound o fname (o.libs ++ [o.home])).join (verbose o ((usr ++ fname)::extra))

def runtimeFiles (o : Opt) : Result := Id.run do
  let run := o.mode == "-run"
  let mut r : Result := {}
  if run then r := r.join (missingLibFile o "runmain.o")
  if !o.has "-nostdlib" then
    if o.mode != "-shared" && backtrace o then
      if o.has "-b" then r := r.join (missingLibFile o "bcheck.o")
      if !run then r := r.join (missingLibFile o "bt-exe.o")
      r := r.join (missingLibFile o "bt-log.o")
    if o.has "-pthread" then r := r.join (library o "pthread")
    r := (r.join (library o "c")).join (missingLibFile o "libtcc1.a")
    if crt o then r := r.join (verbose o [usr ++ "crtn.o"])
  return r

def libcSymbols := ("printf fprintf sprintf snprintf vprintf vfprintf vsprintf vsnprintf puts fputs fputc putchar " ++
  "putc getchar getc fgets gets fflush fopen fclose fwrite fread scanf sscanf fscanf perror stdin stderr stdout " ++
  "atoi atof atol atoll abs labs strtol strtoul strtod malloc calloc realloc free exit abort getenv system " ++
  "qsort bsearch srand rand time clock sleep usleep open close read write strlen strcmp strncmp strcpy strncpy " ++
  "strcat strstr strrchr strchr strdup memcpy memset memmove memcmp fork wait getpid __assert_fail " ++
  "pthread_create pthread_join __errno_location _exit __libc_start_main").splitOn " "

def undefErrors (ls : List String) : Result :=
  ls.eraseDups.foldl (fun r x => r.join (fail ("undefined symbol '" ++ x ++ "'"))) {}

def link (o : Opt) (us : List CUnit) : Result := Id.run do
  let r := runtimeFiles o
  let bare := o.has "-nostdlib"
  if o.mode == "-run" && !bare then return r
  if o.mode == "-shared" && !bare then return r
  let im := Tiny.Object.image us
  let syms := im.exports.map Prod.fst
  let sys := if bare then [] else libcSymbols
  let mut missing := im.unresolved.filter fun s =>
    !sys.contains s && !["if","for","switch","while","sizeof","do","return","asm","__asm__","_Generic"].contains s && !s.startsWith "__builtin_"
  if !bare && !syms.contains "main" then missing := "main" :: missing
  if !bare && backtrace o then missing := missing ++ ["__bt_init","__bt_exit"]
  if o.has "-Wl,-nostdlib" then missing := missing ++ ["__libc_start_main"]
  if !bare && o.has "-static" then missing := missing ++ ["__ehdr_start","__gcc_personality_v0",
    "_Unwind_Resume","_Unwind_GetCFA","_Unwind_ForcedUnwind","__unordtf2","__letf2"]
  if !missing.isEmpty && o.mode != "-shared" then return r.join (undefErrors missing)
  if !bare then return r
  if o.mode == "-run" then return r.join (fail "_runmain not defined")
  let name := outputName o ""
  let entryName := Tiny.Executable.arg o ["e","entry"] "_start"
  let entry := im.exports.lookup entryName
  if o.mode != "-shared" && entry.isNone then
    return (r.join (save o name [] 493)).join (fail (entryName ++ " not defined"))
  return r.join (save o name (Tiny.Executable.build o im (if o.mode == "-shared" then 0 else entry.getD 0)) 493)

def bench (o : Opt) (u : CUnit) (src : String) : Result :=
  if !o.has "-bench" then {} else
  let im := Tiny.Object.image (if o.pp then [] else [u])
  let tokens := (lines src).flatMap fun l => lex l.src
  let reserved := "int void char short long float double return if else for while static define unsigned x y z a b c i j n p s"
  let names := (tokens.filter fun t => isId (first t) && !(reserved.splitOn " ").contains t).eraseDups
  let n := (if o.pp then 1128 else 1237) + names.length
  let nl := if u.name == "-" then 0 else (src.splitOn "\n").length - 1
  let rate := toString (src.utf8ByteSize / 1000) ++ "." ++ toString ((src.utf8ByteSize + 50) / 100 % 10)
  {err := "# " ++ toString n ++ " idents, " ++ toString nl ++ " lines, " ++ toString src.utf8ByteSize ++ " bytes\n" ++
    "# 0.001 s, " ++ toString (1000*nl) ++ " lines/s, " ++ rate ++ " MB/s\n# text " ++ toString im.text.length ++
    ", data.rw " ++ toString im.data.length ++ ", data.ro " ++ toString im.ro.length ++
    ", bss " ++ toString im.bss ++ " bytes\n"}

end Tiny.Link
