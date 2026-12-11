import Tiny.Types
namespace Tiny.Options
open Tiny.Types

def help := "Tiny C Compiler 0.9.28rc - Copyright (C) 2001-2006 Fabrice Bellard\nUsage: tcc [options...] [-o outfile] [-c] infile(s)...\n       tcc [options...] -run infile (or --) [arguments...]\nGeneral options:\n  -c           compile only - generate an object file\n  -o outfile   set output filename\n  -run         run compiled source [with custom stdin: -rstdin FILE]\n  -fflag       set or reset (with 'no-' prefix) 'flag' (see tcc -hh)\n  -Wwarning    set or reset (with 'no-' prefix) 'warning' (see tcc -hh)\n  -w           disable all warnings\n  -v --version show version\n  -vv          show search paths or loaded files\n  -h -hh       show this, show more help\n  -bench       show compilation statistics\n  -            use stdin pipe as infile\n  @listfile    read arguments from listfile\nPreprocessor options:\n  -Idir        add include path 'dir'\n  -Dsym[=val]  define 'sym' with value 'val'\n  -Usym        undefine 'sym'\n  -E           preprocess only\n  -nostdinc    do not use standard system include paths\nLinker options:\n  -Ldir        add library path 'dir'\n  -llib        link with dynamic or static library 'lib'\n  -nostdlib    do not link with standard crt and libraries\n  -r           generate (relocatable) object file\n  -rdynamic    export all global symbols to dynamic linker\n  -shared      generate a shared library/dll\n  -soname      set name for shared library to be used at runtime\n  -Wl,-opt[=val]  set linker option (see tcc -hh)\nDebugger options:\n  -g           generate stab runtime debug info\n  -gdwarf[-x]  generate dwarf runtime debug info\n  -b           compile with built-in memory and bounds checker (implies -g)\n  -bt[N]       link with backtrace (stack dump) support [show max N callers]\nMisc. options:\n  -std=version define __STDC_VERSION__ according to version (c11/gnu11)\n  -x[c|a|b|n]  specify type of the next infile (C,ASM,BIN,NONE)\n  -Bdir        set tcc's private include/library dir\n  -M[M]D       generate make dependency file [ignore system files]\n  -M[M]        as above but no other output\n  -MF file     specify dependency file name\n  -m32/64      defer to i386/x86_64 cross compiler\nTools:\n  create library  : tcc -ar [crstvx] lib [files]\nDiscussion & bug reports:\n  https://lists.nongnu.org/mailman/listinfo/tinycc-devel\n"
def moreHelp := "Tiny C Compiler 0.9.28rc - More Options\nSpecial options:\n  -P -P1                        with -E: no/alternative #line output\n  -dD -dM                       with -E: output #define directives\n  -pthread                      same as -D_REENTRANT and -lpthread\n  -On                           same as -D__OPTIMIZE__ for n > 0\n  -Wp,-opt                      same as -opt\n  -include file                 include 'file' above each input file\n  -nostdlib                     do not link with standard crt/libs\n  -isystem dir                  add 'dir' to system include path\n  -static                       link to static libraries (not recommended)\n  -dumpversion                  print version\n  -print-search-dirs            print search paths\n  -dt                           with -run/-E: auto-define 'test_...' macros\nIgnored options:\n  -arch -C --param -pedantic -pipe -s -traditional\n-W[no-]... warnings:\n  all                           turn on some (*) warnings\n  error[=warning]               stop after warning (any or specified)\n  write-strings                 strings are const\n  unsupported                   warn about ignored options, pragmas, etc.\n  implicit-function-declaration warn for missing prototype (*)\n  discarded-qualifiers          warn when const is dropped (*)\n-f[no-]... flags:\n  unsigned-char                 default char is unsigned\n  signed-char                   default char is signed\n  common                        use common section instead of bss\n  leading-underscore            decorate extern symbols\n  ms-extensions                 allow anonymous struct in struct\n  dollars-in-identifiers        allow '$' in C symbols\n  reverse-funcargs              evaluate function arguments right to left\n  gnu89-inline                  'extern inline' is like 'static inline'\n  asynchronous-unwind-tables    create eh_frame section [on]\n  test-coverage                 create code coverage code\n-m... target specific options:\n  ms-bitfields                  use MSVC bitfield layout\n  no-sse                        disable floats on x86_64\n-Wl,... linker options:\n  -nostdlib                     do not search standard library paths\n  -[no-]whole-archive           load lib(s) fully/only as needed\n  -export-all-symbols           same as -rdynamic\n  -export-dynamic               same as -rdynamic\n  -image-base= -Ttext=          set base address of executable\n  -section-alignment=           set section alignment in executable\n  -rpath=                       set dynamic library search path\n  -enable-new-dtags             set DT_RUNPATH instead of DT_RPATH\n  -soname=                      set DT_SONAME elf tag\n  -Ipath, -dynamic-linker=path  set ELF interpreter to path\n  -Bsymbolic                    set DT_SYMBOLIC elf tag\n  -oformat=[elf32/64-* binary]  set executable output format\n  -init= -fini= -Map= -as-needed -O -z= (ignored)\nPredefined macros:\n  tcc -E -dM - < /dev/null\nSee also the manual for more details.\n"
def version := "tcc version 0.9.28rc 2026-06-12 build@c6162e3 (x86_64 Linux)\n"

def incDirs (home : String) :=
  [home ++ "/include", "/usr/local/include/x86_64-linux-gnu", "/usr/local/include",
   "/usr/include/x86_64-linux-gnu", "/usr/include"]

def libDirs (home : String) :=
  [home, "/usr/lib/x86_64-linux-gnu", "/usr/lib", "/lib/x86_64-linux-gnu", "/lib",
    "/usr/local/lib/x86_64-linux-gnu", "/usr/local/lib"]

def searchDirs (home : String) (sys libs : List String) :=
  "install: " ++ home ++ "\ninclude:\n  " ++ String.intercalate "\n  " (sys ++ incDirs home) ++
  "\nlibraries:\n  " ++ String.intercalate "\n  " (libs ++ libDirs home) ++
  "\nlibtcc1:\n  " ++ libs.headD home ++ "/libtcc1.a\ncrt:\n  /usr/lib/x86_64-linux-gnu\nelfinterp:\n  /lib64/ld-linux-x86-64.so.2\n"

structure Opt where
  home : String := "/usr/local/lib/tcc"
  mode : String := ""
  v : Nat := 0
  flags : List String := []
  files : List (String × String) := []
  lang : String := ""
  output : String := ""
  deps : String := ""
  depFile : String := ""
  inc : List String := []
  sys : List String := []
  libs : List String := []
  defines : List String := []
  force : List String := []
  ar : List String := []
  run : Bool := false
  cross : Bool := false
  busy : Bool := false
  res : Result := {}
  done : Bool := false
  epoch : Nat := 0
  deriving Inhabited

def Opt.has (o : Opt) (f : String) := o.flags.contains f
def Opt.pp (o : Opt) := o.mode == "-E"
def Opt.depOnly (o : Opt) := o.deps == "-M" || o.deps == "-MM"
def Opt.compile (o : Opt) := o.mode == "-c" || (o.depOnly && !o.pp)
def Opt.sysInc (o : Opt) := o.sys ++ if o.has "-nostdinc" then [] else incDirs o.home
def Opt.banner (o : Opt) := if o.v > 0 then version else ""

def Opt.warn (o : Opt) (msg : String) : Opt :=
  if o.has "-w" then o else
  let bad := o.has "-Werror"
  let r := { err := "tcc: " ++ (if bad then "error: " else "warning: ") ++ msg ++ "\n",
             out := if o.pp then "\n" else "", rc := if bad then 1 else 0 : Result }
  { o with res := o.res.join r }

def Opt.error (o : Opt) (msg : String) : Opt :=
  { o with done := true, res := o.res.join { fail msg with out := if o.pp then "\n" else "" } }

def Opt.finish (o : Opt) : Opt := Id.run do
  if o.cross then
    return { o with done := true, res := { rc := 1, err := "tcc: could not run '/workspace/i386-tcc'\n" } }
  let o := { o with res := { o.res with out := o.res.out ++ o.banner } }
  if o.done || o.mode == "-ar" then return o
  if !o.busy then
    let s := if o.v == 0 then help else if o.v == 2 then searchDirs o.home o.sys o.libs else ""
    return { o with done := true, res := o.res.join { out := s } }
  if o.files.isEmpty then return o.error "no input files"
  if o.mode == "-c" then
    if o.files.any (·.1 == "lib") then return o.error "cannot specify libraries with -c"
    if o.files.length > 1 && !o.output.isEmpty then return o.error "cannot specify output file with -c many files"
  return o

def getArg (a : String) : Option String :=
  ["-isystem", "-include", "-rstdin", "-soname", "-MF", "-D", "-U", "-B", "-I", "-L", "-l", "-o", "-x"].find? (a.startsWith ·)

def setArg (o : Opt) (k s : String) : Opt :=
  let o := { o with busy := o.busy || k != "-B" }
  match k with
  | "-o" => { (if o.output.isEmpty then o else o.warn "multiple -o option") with output := s }
  | "-MF" => { o with depFile := s }
  | "-I" => { o with inc := o.inc ++ s.splitOn ":" }
  | "-isystem" => { o with sys := o.sys ++ s.splitOn ":" }
  | "-L" => { o with libs := o.libs ++ s.splitOn ":" }
  | "-l" => { o with files := o.files ++ [("lib",s)] }
  | "-B" => { o with home := s }
  | "-x" =>
    let l := (s.take 1).toString
    if ["a","c","n","b"].contains l then { o with lang := if l == "n" then "" else l }
    else o.warn ("unsupported language '" ++ s ++ "'")
  | "-include" => { o with force := o.force ++ [s] }
  | "-D" =>
    let val := match s.splitOn "=" with
      | n :: vs => n ++ " " ++ if vs.isEmpty then "1" else String.intercalate "=" vs
      | [] => ""
    { o with defines := o.defines ++ ["#define " ++ val] }
  | "-U" => { o with defines := o.defines ++ ["#undef " ++ s] }
  | _ => { o with flags := o.flags ++ [k ++ s] }

def checkLinker (o : Opt) (a : String) : Opt := Id.run do
  let mut skip := false
  let args := (a.drop 4).toString.splitOn ","
  for (opt,i) in args.zipIdx do
    if skip then
      skip := false
      continue
    let key := (((opt.dropWhile (· == '-')).toString.splitOn "=").headD "")
    if ["nostdlib","whole-archive","no-whole-archive","export-all-symbols","export-dynamic",
        "Bsymbolic","enable-new-dtags","as-needed","no-as-needed","O","O1"].contains key || key.startsWith "I" then continue
    if key == "oformat" then
      let fmt := if opt.contains '=' then (opt.splitOn "=").getLast?.getD "" else args[i+1]?.getD ""
      if fmt != "" && !fmt.startsWith "elf64-" && fmt != "binary" then
        return o.error ("unsupported linker option '" ++ opt ++ "'")
    if ["e","entry","image-base","Ttext","section-alignment","rpath","soname","dynamic-linker",
      "oformat","init","fini","Map","z"].contains key then
      skip := !(opt.contains '=')
      if skip && args.length == i+1 then return o.error ("argument to '-Wl," ++ opt ++ "' is missing")
    else return o.error ("unsupported linker option '" ++ opt ++ "'")
  return o

def knownFlags := ["-w","-Werror","-Wall","-Wunsupported","-Wwrite-strings","-Wimplicit-function-declaration",
  "-Wdiscarded-qualifiers","-funsigned-char","-fsigned-char","-fcommon","-fleading-underscore",
  "-fms-extensions","-fdollars-in-identifiers","-freverse-funcargs","-fgnu89-inline","-fasynchronous-unwind-tables",
  "-ftest-coverage","-mms-bitfields","-msse","-pie","-nostdlib","-nostdinc","-pthread","-rdynamic",
  "-static","-b","-bench","-MP"]

def setFlag (o : Opt) (a : String) : Opt := Id.run do
  let o := { o with busy := true, flags := o.flags ++ [a] }
  if ["-c","-shared","-r","-run","-E"].contains a then
    let o := if o.mode.isEmpty then o else o.warn (a ++ ": overriding compiler action already specified")
    return { o with mode := a, run := o.run || a == "-run" }
  if ["-MD","-MMD","-M","-MM"].contains a then return { o with deps := a }
  if a.startsWith "-Wl," then return checkLinker o a
  if knownFlags.contains (a.replace "no-" "") ||
      ["-P","-O","-bt","-std","-d","-g","-Werror=","-Wno-error="].any (a.startsWith ·) then return o
  if ["-f","-W","-m"].any (a.startsWith ·) ||
      ["-C","-pipe","-s","-traditional","-pedantic","-arch","--param"].contains a then
    return if o.has "-Wunsupported" then o.warn ("unsupported option '" ++ a ++ "'") else o
  return o.error ("invalid option -- '" ++ a ++ "'")

def listArgs (s : String) : List String := Id.run do
  let mut acc := []
  let mut word := ""
  let mut q := false
  let mut esc := false
  for c in s.toList do
    if esc then
      esc := false
      if c != '"' && c != '\\' then word := word.push '\\'
      word := word.push c
    else if c == '\\' then esc := true
    else if c == '"' then q := !q
    else if c.isWhitespace && !q then
      if !word.isEmpty then acc := word :: acc
      word := ""
    else word := word.push c
  if !word.isEmpty then acc := word :: acc
  return acc.reverse

def parse (args : List String) (lists : Inputs := []) (env : List (String × String) := []) : Opt × Option String := Id.run do
  let paths := fun k => ((env.lookup k).map (·.splitOn ":")).getD []
  let mut o : Opt := {sys := paths "C_INCLUDE_PATH", libs := paths "LIBRARY_PATH"}
  let mut rest := args
  for _ in [:65536] do
    if o.done then break
    let a :: tail := rest | break
    rest := tail
    if a.startsWith "@" then
      let name := (a.drop 1).toString
      let some bs := lists.lookup name | return (o, some name)
      rest := listArgs (str bs) ++ rest
    else if !a.startsWith "-" || a == "-" then
      o := { o with busy := true, files := o.files ++ [(o.lang,a)] }
      if o.run then break
    else if a == "--" then
      if o.run then break
    else if a == "-version" || a == "--version" || (a.startsWith "-v" && (a.drop 1).toString.toList.all (· == 'v')) then
      o := { o with v := o.v + if a.endsWith "version" then 1 else a.length - 1 }
    else if a == "-m32" || a == "-m64" then o := { o with cross := a == "-m32" }
    else if ["-h","--help","-?","-hh","-dumpversion","-dumpmachine"].contains a then
      let msg := match a with
        | "-dumpversion" => "0.9.28rc\n"
        | "-dumpmachine" => "x86_64-pc-linux-gnu\n"
        | "-hh" => moreHelp
        | _ => help
      return ({ o with done := true, res := o.res.join { out := msg } }, none)
    else if a == "-ar" || a == "-print-search-dirs" then
      if o.busy then o := o.error ("cannot parse " ++ a ++ " here")
      else if a == "-ar" then o := { o with mode := a, ar := rest }
      else o := { o with done := true, res := o.res.join { out := searchDirs o.home o.sys o.libs } }
      break
    else if a.startsWith "-Wp," then rest := (a.drop 4).toString.splitOn "," ++ rest
    else if a.startsWith "-run" && a != "-run" then rest := "-run" :: (listArgs (a.drop 4).toString ++ rest)
    else if let some k := getArg a then
      let mut v := (a.drop k.length).toString
      if v.isEmpty then
        let val :: xs := rest | o := o.error ("argument to '" ++ a ++ "' is missing"); break
        v := val
        rest := xs
      o := setArg o k v
    else
      if a == "-arch" || a == "--param" then rest := rest.drop 1
      o := setFlag o a
  return (({o with inc := o.inc ++ paths "CPATH"} : Opt).finish, none)
end Tiny.Options
