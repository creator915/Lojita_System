import LojitaCtx.Posix.Types
namespace Fetch.Types

def fields : List String := ["project","description","head","pending","version","created","languages","dependencies","authors","last-change","contributors","url","commits","churn","lines-of-code","size","license"]
def langKeys : List String := ["abnf","abap","ada","agda","arduino","assembly","ats","autohotkey","bash","c","cmake","c#","ceylon","clojure","coffeescript","coldfusion","coq","c++","crystal","css","cuda","d","dart","dockerfile","emacs-lisp","elixir","elm","emojicode","erlang","f#","fish","forth","fortran","fortranmodern","gdscript","glsl","go","graphql","groovy","haskell","haxe","hcl","hlsl","holyc","html","idris","java","javascript","json","jsonnet","jsx","julia","jupyter-notebooks","kotlin","llvm","lean","lisp","lua","makefile","markdown","modelica","nim","nix","ocaml","objective-c","odin","openscad","org","oz","pascal","perl","php","powershell","processing","prolog","protocol-buffers","purescript","python","qml","r","racket","raku","razor","renpy","ruby","rust","sass","scala","scheme","shell","solidity","sql","svelte","svg","swift","systemverilog","tcl","tex","text","toml","tsx","typescript","typst","vala","verilog","vhdl","vimscript","visualbasic","vue","webassembly","wolfram","xsl","xaml","xml","yaml","zig","zsh"]
def langNames : List String := ["ABNF","ABAP","Ada","Agda","Arduino C++","Assembly","ATS","AutoHotKey","BASH","C","CMake","C#","Ceylon","Clojure","CoffeeScript","ColdFusion","Coq","C++","Crystal","CSS","CUDA","D","Dart","Dockerfile","Emacs Lisp","Elixir","Elm","Emojicode","Erlang","F#","Fish","Forth","FORTRAN Legacy","FORTRAN Modern","GDScript","GLSL","Go","GraphQL","Groovy","Haskell","Haxe","HCL","HLSL","HolyC","HTML","Idris","Java","JavaScript","JSON","Jsonnet","JSX","Julia","Jupyter Notebooks","Kotlin","LLVM","Lean","Common Lisp","Lua","Makefile","Markdown","Modelica","Nim","Nix","OCaml","Objective-C","Odin","OpenSCAD","Org","Oz","Pascal","Perl","PHP","PowerShell","Processing","Prolog","Protocol Buffers","PureScript","Python","QML","R","Racket","Raku","Razor","Ren'Py","Ruby","Rust","Sass","Scala","Scheme","Shell","Solidity","SQL","Svelte","SVG","Swift","SystemVerilog","TCL","TeX","Plain Text","TOML","TSX","TypeScript","Typst","Vala","Verilog","VHDL","Vim Script","Visual Basic","Vue","WebAssembly","Wolfram","XSL","XAML","XML","YAML","Zig","Zsh"]

structure Options where
  input : String := "."
  disabled : List String := []
  noTitle : Bool := false
  numAuthors : Nat := 3
  numLanguages : Nat := 6
  numChurns : Nat := 3
  pool : Option Nat := none
  exclude : List String := []
  noBots : Option String := none
  noMerges : Bool := false
  email : Bool := false
  http : Bool := false
  hideToken : Bool := false
  hidden : Bool := false
  types : List String := ["programming", "markup"]
  textColors : List Nat := []
  iso : Bool := false
  separator : String := "plain"
  noBold : Bool := false
  asciiInput : Option String := none
  asciiColors : List Nat := []
  asciiLang : String := ""
  trueColor : String := "auto"
  image : String := ""
  protocol : String := ""
  resolution : Nat := 64
  noPalette : Bool := false
  noArt : Bool := false
  nerd : Bool := false
  format : String := ""
  special : String := ""
  deriving Inhabited

structure SourceStats where
  languages : List (String × Nat) := []
  dependencies : String := ""
  license : String := ""
  deriving Inhabited, Repr

structure Author where
  name : String
  email : String
  count : Nat
  percent : Nat
  deriving Inhabited, Repr

structure Info where
  username : String := ""
  gitVersion : String := ""
  repoName : String := ""
  branches : Nat := 0
  tags : Nat := 0
  description : Option String := none
  shortId : String := ""
  refs : List String := []
  added : Nat := 0
  deleted : Nat := 0
  modified : Nat := 0
  version : String := ""
  created : String := ""
  stats : SourceStats := {}
  authors : List Author := []
  lastChange : String := ""
  contributors : Nat := 0
  url : String := ""
  commits : Nat := 0
  shallow : Bool := false
  churns : List (String × Nat) := []
  poolSize : Nat := 0
  size : String := ""
  files : Nat := 0
  deriving Inhabited, Repr

def SourceStats.loc (st : SourceStats) : Nat := (st.languages.map Prod.snd).sum

def Options.showField (o : Options) (key : String) : Bool := !(o.disabled.contains key)

end Fetch.Types
