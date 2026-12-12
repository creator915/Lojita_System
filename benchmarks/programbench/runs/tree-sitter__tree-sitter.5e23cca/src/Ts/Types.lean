import LojitaCtx.Posix.Types
namespace Ts.Types

abbrev Assoc := List (String × String)

def join (a b : String) : String :=
  if b.startsWith "/" || a.isEmpty then b else if b.isEmpty then a
  else if a.endsWith "/" then a ++ b else a ++ "/" ++ b

def norm (s : String) : String :=
  let parts := (s.splitOn "/").foldl (fun (r : List String) x =>
    if x == "" || x == "." then r else if x == ".." then r.drop 1 else x :: r) []
  String.intercalate "/" (parts.reverse.dropWhile (· == "work" && s.startsWith "/work/"))

structure Ctx where
  cmd : String := ""
  opts : Assoc := []
  paths : List String := []
  files : Assoc := []
  dirs : List String := [""]
  env : Assoc := []
  tty : Bool := false
  stdin : String := ""
  cwd : String := "/work"
  deriving Inhabited

def Ctx.has (c : Ctx) (k : String) := (c.opts.lookup k).isSome
def Ctx.get (c : Ctx) (k : String) (d : String := "") := (c.opts.lookup k).getD d
def Ctx.getenv (c : Ctx) (k : String) (d : String := "") := (c.env.lookup k).getD d
def Ctx.read (c : Ctx) (p : String) := c.files.lookup (norm p)
def Ctx.isDir (c : Ctx) (p : String) := c.dirs.contains (norm p)
def Ctx.exists (c : Ctx) (p : String) := (c.read p).isSome || c.isDir p
def Ctx.abs (c : Ctx) (p : String) := join c.cwd p

structure Out where
  code : UInt32 := 0
  stdout : String := ""
  stderr : String := ""
  writes : Assoc := []
  dirs : List String := []
  deriving Inhabited

def error (msg : String) : Out := {code := 1, stderr := "\x1b[31mError:\x1b[0m " ++ msg ++ "\n"}
def warning (msg : String) := "\x1b[33mWarning:\x1b[0m " ++ msg ++ "\n"
def enoent := "No such file or directory (os error 2)"
def trim (s : String) := s.trimAscii.toString

inductive J where
  | null
  | bool (b : Bool)
  | num (s : String)
  | str (s : String)
  | arr (xs : List J)
  | obj (xs : List (String × J))
  deriving Inhabited

def J.fields : J → List (String × J) | .obj xs => xs | _ => []
def J.items : J → List J | .arr xs => xs | _ => []
def J.get (j : J) (k : String) : J := (j.fields.lookup k).getD .null
def J.has (j : J) (k : String) := (j.fields.lookup k).isSome
def J.asStr (j : J) (d : String := "") := match j with | .str s => s | _ => d
def J.string (j : J) (k : String) (d : String := "") := (j.get k).asStr d
def J.set (j : J) (k : String) (v : J) : J :=
  .obj (if j.has k then j.fields.map fun (x,y) => (x, if x == k then v else y)
    else j.fields ++ [(k,v)])

def quote (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun
    | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
    | '\x08' => "\\b" | '\x0c' => "\\f" | ch => String.singleton ch) ++ "\""

def indent (n : Nat) : String := String.ofList (List.replicate n ' ')

def render : Nat → Nat → J → String
  | 0, _, _ => "null"
  | n+1, i, j =>
    let block := fun a (xs : List String) b =>
      if xs.isEmpty then a ++ b
      else a ++ "\n" ++ (String.intercalate ",\n" (xs.map (indent (i+2) ++ ·))) ++ "\n" ++ indent i ++ b
    match j with
    | .null => "null"
    | .bool b => toString b
    | .num s => s
    | .str s => quote s
    | .arr xs => block "[" (xs.map (render n (i+2))) "]"
    | .obj xs => block "{" (xs.map fun (k,v) => quote k ++ ": " ++ render n (i+2) v) "}"

def J.pretty (j : J) := render 256 0 j

abbrev Chars := List Char
def unhex (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87

def parseString (acc : String) : Chars → Option (String × Chars)
  | [] => none
  | '"'::xs => some (acc, xs)
  | '\\'::'u'::a::b::c::d::xs =>
    let n := [a,b,c,d].foldl (fun v ch => v * 16 + unhex ch) 0
    parseString (acc.push (Char.ofNat n)) xs
  | '\\'::ch::xs =>
    let v := match ch with
      | 'r' => '\r' | 'n' => '\n' | 't' => '\t' | 'b' => '\x08' | 'f' => '\x0c' | _ => ch
    parseString (acc.push v) xs
  | ch::xs => parseString (acc.push ch) xs

def skipWS (xs : Chars) := xs.dropWhile Char.isWhitespace

def parseMembers (parse : Chars → Option (J × Chars)) (obj : Bool) :
    Nat → List (String × J) → Chars → Option (J × Chars)
  | 0, _, _ => none
  | n+1, acc, xs => do
    let xs := skipWS xs
    let term := if obj then '}' else ']'
    if xs.head? == some term then
      return (if obj then .obj acc.reverse else .arr (acc.reverse.map Prod.snd), xs.drop 1)
    let mut ys := xs
    let mut k := ""
    if obj then
      let '"'::ks := xs | none
      let (name,rest) ← parseString "" ks
      let ':'::zs := skipWS rest | none
      k := name
      ys := zs
    let (v,rest) ← parse ys
    let rest := skipWS rest
    let acc := (k,v)::acc
    if rest.head? == some term then
      return (if obj then .obj acc.reverse else .arr (acc.reverse.map Prod.snd), rest.drop 1)
    let ','::zs := rest | none
    if (skipWS zs).head? == some term then none else parseMembers parse obj n acc zs

def parseValue : Nat → Chars → Option (J × Chars)
  | 0, _ => none
  | n+1, xs => match skipWS xs with
    | 'n'::'u'::'l'::'l'::ys => some (.null, ys)
    | 't'::'r'::'u'::'e'::ys => some (.bool true, ys)
    | 'f'::'a'::'l'::'s'::'e'::ys => some (.bool false, ys)
    | '"'::ys => (parseString "" ys).map fun (s,zs) => (.str s,zs)
    | '{'::ys => parseMembers (parseValue n) true 100000 [] ys
    | '['::ys => parseMembers (parseValue n) false 100000 [] ys
    | ys =>
      let number := fun (c : Char) => c.isDigit || ['-','+','e','E','.'].contains c
      let v := ys.takeWhile number
      if v.isEmpty then none else some (.num (String.ofList v),ys.drop v.length)

def parseJson (s : String) : Option J := do
  let (j,xs) ← parseValue 256 s.toList
  if (skipWS xs).isEmpty then some j else none

def Ctx.json (c : Ctx) (p : String) := (c.read p).bind parseJson
end Ts.Types
