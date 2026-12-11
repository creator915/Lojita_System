import FdFind.Types
import LojitaCtx.Posix.Types
namespace FdFind.OutColor

open FdFind.Types LojitaCtx.Posix

private structure Sgr where
  attrs : List Nat := []
  bg : List Nat := []
  fg : List Nat := []
  ul : List Nat := []

private def Sgr.read (s : Sgr) : List Nat → Sgr
  | [] => s
  | (n :: 5 :: c :: xs) =>
    if (n == 38 || n == 48 || n == 58) && c <= 255 then
      let cs := [n,5,c]
      let s := if n == 38 then {s with fg := cs} else if n == 48 then {s with bg := cs} else {s with ul := cs}
      s.read xs
    else (one s n).read (5 :: c :: xs)
  | (n :: 2 :: r :: g :: b :: xs) =>
    if (n == 38 || n == 48 || n == 58) && r <= 255 && g <= 255 && b <= 255 then
      let cs := [n,2,r,g,b]
      let s := if n == 38 then {s with fg := cs} else if n == 48 then {s with bg := cs} else {s with ul := cs}
      s.read xs
    else (one s n).read (2 :: r :: g :: b :: xs)
  | n :: xs => (one s n).read xs
where one (a : Sgr) (n : Nat) : Sgr :=
  if n == 0 then {} else
  if n > 0 && n < 10 then {a with attrs := n :: a.attrs} else
  if n == 22 then {a with attrs := a.attrs.filter (fun i => i != 1 && i != 2)} else
  if n == 25 then {a with attrs := a.attrs.filter (fun i => i != 5 && i != 6)} else
  if n >= 23 && n <= 29 then {a with attrs := a.attrs.filter (· != n - 20)} else
  if n >= 30 && n <= 37 || n >= 90 && n <= 97 then {a with fg := [n]} else
  if n == 39 then {a with fg := []} else
  if n >= 40 && n <= 47 || n >= 100 && n <= 107 then {a with bg := [n]} else
  if n == 49 then {a with bg := []} else
  if n == 59 then {a with ul := []} else a

private def sgr (s : String) : String :=
  if s == "target" then s else
  match (s.splitOn ";").mapM String.toNat? with
  | none => ""
  | some ns =>
    let style := Sgr.read {} ns
    let attrs := [1,2,3,4,5,6,7,8,9].filter style.attrs.contains
    ";".intercalate ((attrs ++ style.bg ++ style.fg ++ style.ul).map toString)

structure Palette where
  kind : List (String × String) := []
  ext : List (String × String) := []
  deriving Inhabited

private def addRule (p : Palette) (rule : String) : Palette :=
  match rule.splitOn "=" with
  | [k,v] => if k.startsWith "*" then
      {p with ext := ((k.drop 1).toString, sgr v) :: p.ext}
    else {p with kind := (k, sgr v) :: p.kind}
  | _ => p

private def readRules (p : Palette) (spec : String) : Palette :=
  (spec.splitOn ":").foldl addRule p

private def baseRules :=
  "di=01;34:ln=01;36:pi=33:so=01;35:bd=40;33;01:cd=40;33;01:su=37;41:sg=30;43:tw=30;42:ow=34;42:st=37;44:ex=01;32"

private def fallbackRules :=
  "di=38;5;81:ln=38;5;203:or=48;5;203;38;5;16:ex=1;38;5;203:pi=48;5;81;38;5;16:st=0:tw=34;42:*.7z=4;38;5;203:*.a=1;38;5;203:*.bin=4;38;5;203:*.bmp=38;5;208:*.bz2=4;38;5;203:*.class=38;5;243:*.deb=4;38;5;203:*.dll=1;38;5;203:*.exe=1;38;5;203:*.flac=38;5;208:*.gif=38;5;208:*.gz=4;38;5;203:*.ico=38;5;208:*.iso=4;38;5;203:*.jar=4;38;5;203:*.jpeg=38;5;208:*.jpg=38;5;208:*.log=38;5;243:*.markdown=38;5;185:*.md=38;5;185:*.mp3=38;5;208:*.o=38;5;243:*.pdf=38;5;186:*.png=38;5;208:*.rar=4;38;5;203:*.rpm=4;38;5;203:*.rst=38;5;185:*.so=1;38;5;203:*.svg=38;5;208:*.tar=4;38;5;203:*.tbz=4;38;5;203:*.tgz=4;38;5;203:*.tiff=38;5;208:*.txt=38;5;185:*.wav=38;5;208:*.xz=4;38;5;203:*.zip=4;38;5;203:*.avi=38;5;208:*.c=38;5;48:*.cc=38;5;48:*.cpp=38;5;48:*.css=38;5;48:*.csv=38;5;185:*.cxx=38;5;48:*.doc=38;5;186:*.docx=38;5;186:*.epub=38;5;186:*.go=38;5;48:*.h=38;5;48:*.hh=38;5;48:*.hpp=38;5;48:*.htm=38;5;185:*.html=38;5;185:*.js=38;5;48:*.json=38;5;149:*.less=38;5;48:*.m4a=38;5;208:*.mkv=38;5;208:*.mov=38;5;208:*.mp4=38;5;208:*.odt=38;5;186:*.ogg=38;5;208:*.ppt=38;5;186:*.rs=38;5;48:*.scss=38;5;48:*.toml=38;5;149:*.ts=38;5;48:*.tsx=38;5;48:*.xls=38;5;186:*.xlsx=38;5;186:*.yaml=38;5;149:*.yml=38;5;149:*.bash=38;5;48:*.bib=38;5;149:*.clj=38;5;48:*.cmake=38;5;149:*.cs=38;5;48:*.dart=38;5;48:*.el=38;5;48:*.erl=38;5;48:*.ex=38;5;48:*.exs=38;5;48:*.fish=38;5;48:*.fs=38;5;48:*.fsx=38;5;48:*.hs=38;5;48:*.java=38;5;48:*.kt=38;5;48:*.kts=38;5;48:*.lisp=38;5;48:*.lua=38;5;48:*.make=38;5;149:*.ml=38;5;48:*.mli=38;5;48:*.php=38;5;48:*.pl=38;5;48:*.pm=38;5;48:*.ps1=38;5;48:*.py=38;5;48:*.pyc=38;5;243:*.r=38;5;48:*.rb=38;5;48:*.scala=38;5;48:*.sh=38;5;48:*.sql=38;5;48:*.swift=38;5;48:*.tcl=38;5;48:*.tex=38;5;48:*.vim=38;5;48:*.zsh=38;5;48:*.bak=38;5;243:*.bz=4;38;5;203:*.cache=38;5;243:*.cfg=38;5;149:*.conf=38;5;149:*.cr=38;5;48:*.diff=38;5;48:*.eps=38;5;208:*.ignore=38;5;149:*.ini=38;5;149:*.ipynb=38;5;48:*.lock=38;5;243:*.orig=38;5;243:*.otf=38;5;208:*.patch=38;5;48:*.ps=38;5;186:*.swp=38;5;243:*.tmp=38;5;243:*.ttf=38;5;208:*.mpeg=38;5;208:*.apk=4;38;5;203:*.arj=4;38;5;203:*.bat=1;38;5;203:*.elm=38;5;48:*.flv=38;5;208:*.gradle=38;5;48:*.groovy=38;5;48:*.hxx=38;5;48:*.m4v=38;5;208:*.nix=38;5;149:*.rlib=38;5;243:*.vob=38;5;208:*.desktop=38;5;149:*.img=4;38;5;203:*.pgm=38;5;208:*.ppm=38;5;208:*cmakelists.txt=38;5;149:*contributing.md=38;5;185:*copying=38;5;249:*gnumakefile=38;5;149:*license=38;5;249:*license.md=38;5;185:*license.txt=38;5;185:*makefile=38;5;149:*readme=48;5;186;38;5;16:*readme.md=48;5;186;38;5;16:*todo=1:*todo.md=1:*.ds_store=38;5;243:*.fdignore=38;5;149:*.gitattributes=38;5;149:*.gitconfig=38;5;149:*.gitignore=38;5;149:*.gitmodules=38;5;149:*cargo.lock=38;5;243:*cargo.toml=38;5;149:*dockerfile=38;5;149:*build.gradle=38;5;48:*composer.json=38;5;149:*install.sh=38;5;48:*my.ignore=38;5;149:*package-lock.json=38;5;243:*package.json=38;5;149:*pyproject.toml=38;5;149:*requirements.txt=38;5;149:*yarn.lock=38;5;243:*todo.txt=1:*~=38;5;243"

def palette (rt : RunEnv) : Palette :=
  readRules (readRules {} baseRules) ((rt.var "LS_COLORS").getD fallbackRules)

private def Palette.style? (p : Palette) (key : String) : Option String :=
  (p.kind.find? (fun kv => kv.1 == key)).map Prod.snd

def Palette.style (p : Palette) (key : String) : String :=
  ((p.style? key).orElse fun _ => p.style? "no").getD ""

private def Palette.special (p : Palette) (k : String) : Bool :=
  ((p.style? k).getD "") != ""

private def Palette.byName (p : Palette) (name : String) : String :=
  let lower := name.toLower
  ((p.ext.find? (fun kv => lower.endsWith kv.1.toLower)).map Prod.snd).getD (p.style "fi")

private def bit (mode mask : Nat) : Bool := mode &&& mask != 0

def Palette.dirStyle (p : Palette) (mode : Nat) : String :=
  if bit mode 0o1000 && bit mode 0o2 && p.special "tw" then p.style "tw" else
  if bit mode 0o2 && p.special "ow" then p.style "ow" else
  if bit mode 0o1000 && p.special "st" then p.style "st" else p.style "di"

private def Palette.statStyle (p : Palette) (name : String) (st : StatObs) : String :=
  match st.kind with
  | .directory => p.dirStyle st.mode
  | .fifo => p.style "pi"
  | .socket => p.style "so"
  | .block => p.style "bd"
  | .tty => p.style "cd"
  | .symlink => p.style "ln"
  | .regular =>
    if bit st.mode 0o4000 && p.special "su" then p.style "su" else
    if bit st.mode 0o2000 && p.special "sg" then p.style "sg" else
    if bit st.mode 0o111 && p.special "ex" then p.style "ex" else
    if st.nlink > 1 && p.special "mh" then p.style "mh" else p.byName name

def Palette.entryStyle (p : Palette) (e : Entry) : String :=
  if e.stat.kind == .symlink then
    let ln := p.style "ln"
    match e.target with
    | none => (p.style? "or").getD (if ln == "target" then "" else ln)
    | some _ => if ln == "target" then "" else ln
  else p.statStyle e.name e.stat

def paint (sty s : String) : String :=
  if sty.isEmpty || s.isEmpty then s else "\x1b[" ++ sty ++ "m" ++ s ++ "\x1b[0m"

end FdFind.OutColor
