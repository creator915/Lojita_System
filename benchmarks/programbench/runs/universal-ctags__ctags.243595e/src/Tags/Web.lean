import Tags.Types
namespace Tags.Web
open Tags.Types

structure Tok where
  x : String := ""
  ln : Nat := 0
  gap : Bool := false
  stop : Nat := 0
  deriving Inhabited

abbrev Tokens := Array Tok

def tok (t : Tokens) (i : Nat) : Tok := t[i]?.getD {}
def val (t : Tokens) (i : Nat) : String := (tok t i).x
def nxt (t : Tokens) (i : Nat) : Nat := max (i+1) (tok t i).stop
def wordChar (c : Char) : Bool := isIdent c || c == '$' || c == '#'
def named (x : String) : Bool := x.toList.head?.any wordChar
def key (x : String) : String :=
  if x.startsWith "\"" || x.startsWith "'" then take (drop x 1) (x.length-2) else x

-- Keep original token spacing for signatures; link each balanced group to its exit.
def lex (s : Src) : Tokens := Id.run do
  let cs := (if s.content == "" then String.intercalate "\n" s.lines.toList else s.content).toList.toArray
  let ch := fun (i : Nat) => cs[i]?.getD '\x00'
  let mut t : Tokens := #[]
  let mut stack : List Nat := []
  let mut line := 1
  let mut gap := false
  let mut i := 0
  for _ in [:cs.size] do
    if i >= cs.size then break
    let c := ch i
    let d := ch (i+1)
    let start := i
    let ln := line
    i := i+1
    if c.isWhitespace then
      if c == '\n' then line := line+1
      gap := true
      continue
    if (c == '/' && d == '/') || (start == 0 && c == '#' && d == '!') then
      for j in [i:cs.size] do
        if ch j == '\n' then break
        i := j+1
      gap := true
      continue
    if c == '/' && d == '*' then
      i := i+1
      for j in [i:cs.size] do
        i := j+1
        if ch j == '\n' then line := line+1
        if ch j == '*' && ch i == '/' then
          i := i+1
          break
      gap := true
      continue
    if wordChar c then
      for j in [i:cs.size] do
        if !wordChar (ch j) then break
        i := j+1
    else if ['"', '\'', '\u0060'].contains c ||
        (c == '/' && s.lang != "Java" &&
          ["=", "(", "[", ",", ":", "return", "=>", "!", ";"].contains (val t (t.size-1))) then
      let mut esc := false
      let mut cls := false
      for j in [i:cs.size] do
        let a := ch j
        if a == '\n' then
          if c != '\u0060' && !esc then break
          line := line+1
        i := j+1
        if esc then esc := false
        else if a == '\\' then esc := true
        else if a == c && !cls then break
        else if c == '/' && a == '[' then cls := true
        else if c == '/' && a == ']' then cls := false
    else if (c == '=' && (d == '>' || d == '=')) then i := i+1
    else if c == '.' && d == '.' && ch (i+1) == '.' then i := i+2
    let x := String.ofList (cs.extract start i).toList
    if ['(', '[', '{'].contains c then stack := t.size :: stack
    else if [')', ']', '}'].contains c then
      if let j :: js := stack then
        stack := js
        let z := t.size+1
        t := t.modify j fun a => {a with stop := z}
    t := t.push { x, ln, gap }
    gap := false
  return t

def render (t : Tokens) (b e : Nat) (space := false) : String := Id.run do
  let mut r := ""
  for i in [b:min e t.size] do
    let a := tok t i
    if space && i > b && a.gap then r := r ++ " "
    r := r ++ a.x
  return r

def generic (t : Tokens) (b : Nat) : Nat := Id.run do
  if val t b != "<" then return b
  let mut dep := 0
  for i in [b:t.size] do
    match val t i with
    | "<" => dep := dep+1
    | ">" =>
      dep := dep-1
      if dep == 0 then return i+1
    | ";" => break
    | _ => pure ()
  return b

def dotted (t : Tokens) (b : Nat) : Nat := Id.run do
  let mut i := b+1
  for _ in [b:t.size] do
    if val t i != "." then break
    i := i+2
  return i

-- Seek at the current nesting level only, allowing semicolon-free declarations.
def seek (t : Tokens) (b e : Nat) (ends : List String)
    (asi := false) (types := false) : Nat := Id.run do
  let mut i := b
  for _ in [b:e] do
    if i >= e then break
    let x := val t i
    if ends.contains x then break
    if asi && i > b && (tok t i).ln > (tok t (i-1)).ln && (named x || x == "@") &&
        ![".", "=", "=>", ":", "+", "-", "|", "&", ",", "new", "return"].contains (val t (i-1)) then break
    i := if types && x == "<" then max (i+1) (generic t i) else nxt t i
  return min i e

def mods (t : Tokens) (b e : Nat) (java : Bool) : Nat × String × String := Id.run do
  let mut i := b
  let mut acc := ""
  let mut mode := ""
  for _ in [b:e] do
    let x := val t i
    let y := val t (i+1)
    if x == "@" && y != "interface" then
      i := dotted t (i+1)
      if val t i == "(" then i := nxt t i
      continue
    if !java && ["(", "=", ":", ";", ",", "?", "}"].contains y then break
    if ["private", "protected", "public"].contains x then acc := x
    else if ["abstract", "get", "set", "*"].contains x && (!java || x == "abstract") then mode := x
    else if !(if java then ["static", "final", "synchronized", "volatile", "transient",
        "native", "strictfp", "default", "sealed"] else
        ["readonly", "async", "static", "override", "declare", "export", "default", "accessor"]).contains x then break
    i := i+1
  return (i, acc, mode)

structure Scope where
  path : String := ""
  kind : String := ""
  localBody : Bool := false
  deriving Inhabited

def emit (sc : Scope) (a : Tok) (k : String) : Tag :=
  { tag (key a.x) a.ln k with scope := sc.path, scopeKind := sc.kind }

def inside (sc : Scope) (a : Tok) (kind : String) : Scope :=
  { path := joinScope sc.path (key a.x), kind }

def parents (t : Tokens) (b e : Nat) : String := Id.run do
  let mut r := ""
  for i in [b:e] do
    let x := val t i
    if x == "extends" || x == "implements" then
      if r != "" then r := r ++ ","
    else if x == "permits" then break
    else r := r ++ x
  return r

def jtag (sc : Scope) (a : Tok) (k acc mode : String) (last : Tok) : Tag :=
  let access := if sc.path == "" then "" else if acc != "" then acc
    else if sc.kind == "interface" || sc.kind == "annotation" then "public" else "default"
  { emit sc a k with
    access, file := access == "private", endLine := last.ln,
    extra := if access == "private" then "fileScope" else "",
    impl := if mode == "abstract" then mode else "" }

def javaDecl (t : Tokens) (sc : Scope) (i e : Nat) (acc mode : String) :
    Array Tag × Nat × Option Nat := Id.run do
  let v := val t
  let a := generic t i
  if !named (v a) || ["return", "new", "throw", "case", "break", "continue", "assert"].contains (v a) then
    return (#[], i+1, none)
  let mut j := generic t (dotted t a)
  for _ in [j:e] do
    if v j != "[" then break
    j := nxt t j
  if !sc.localBody && v (a+1) == "(" then j := a
  if !named (v j) then return (#[], max (i+1) j, none)
  let mut p := j+1
  if v p == "(" && !sc.localBody then
    let q := nxt t p
    let z := seek t q e ["{",";"]
    let last := nxt t z
    let m := jtag sc (tok t j) "m" acc mode (tok t (last-1))
    return (#[{m with signature := render t p q true}], last, if v z == "{" then some z else none)
  let mut out := #[]
  for _ in [j:e] do
    if !named (v j) then break
    p := seek t (j+1) e [";", ",", ")", ":"] false true
    let a := tok t j
    if sc.localBody then
      out := out.push {tag a.x a.ln "l" with
        endLine := (tok t p).ln,
        qual := some (joinScope sc.path a.x)}
    else out := out.push (jtag sc a "f" acc mode (tok t p))
    if v p != "," then break
    j := p+1
  return (out, p+1, none)

def params (t : Tokens) (sc fn : Scope) (b e : Nat) : Array Tag := Id.run do
  let mut out := #[]
  let mut i := b
  for _ in [b:e] do
    if i >= e then break
    let (j, acc, _) := mods t i e false
    let a := tok t (if val t j == "..." then j+1 else j)
    if named a.x then
      if acc != "" then out := out.push {emit sc a "p" with access := acc}
      else out := out.push (emit fn a "z")
    i := seek t i e [","] false true + 1
  return out

def nested (sc : Scope) : Bool := ["method","function","generator","getter","setter"].contains sc.kind

def walk (t : Tokens) (lang : String) (fuel b e : Nat) (sc : Scope) : Array Tag := Id.run do
  match fuel with
  | 0 => return #[]
  | fuel+1 =>
    let sub := walk t lang fuel
    let java := lang == "Java"
    let ts := lang == "TypeScript"
    let js := !java && !ts
    let obj := sc.kind == "variable" || sc.kind == "property"
    let member := obj || (sc.kind == "class" && !sc.localBody) || sc.kind == "interface"
    let v := val t
    let atT := tok t
    let mut out := #[]
    let mut i := b
    let mut enumerating := sc.kind == "enum"
    let mut binding := ""
    for _ in [b:e] do
      if i >= e then break
      if v i == ";" then
        enumerating := false
        binding := ""
        i := i+1
        continue
      if v i == "," then
        i := i+1
        continue
      let (j, acc, mode) := mods t i e java
      let x := v j
      let y := v (j+1)
      if j >= e then break
      if enumerating then
        let z := seek t j e [",",";"]
        if named x || x != key x then
          out := out.push (if java then jtag sc (atT j) "e" acc mode (atT (z-1)) else emit sc (atT j) "e")
        i := z
        continue
      if java && (x == "package" || x == "import") then
        let z := seek t j e [";"]
        let n := if y == "static" then j+2 else j+1
        out := out.push {tag (render t n z) (atT n).ln "p" with
          role := if x == "package" then "" else "imported", endLine := (atT z).ln}
        i := z+1
        continue
      if x == "{" then
        if sc.localBody || !member then out := out ++ sub (j+1) (nxt t j-1) sc
        i := nxt t j
        continue
      if java && sc.localBody && ["if","for","while","switch","catch","synchronized"].contains x then
        i := nxt t (j+1)
        continue
      let mut a := atT j
      let mut p := j+1
      let mut host := sc
      let mut decl := binding
      let mut direct := x
      let mut assigned := false
      let mut meth := member
      binding := ""
      if java && x == "@" && y == "interface" then
        direct := "annotation"
        p := j+2
      else if ts && x == "const" && y == "enum" then
        direct := "enum"
        p := j+2
      else if !java && !member && (["var","let","const"].contains x || decl != "") then
        let n := if decl == "" then j+1 else j
        if decl == "" then decl := x
        a := atT n
        p := nxt t n
        if ts && v p == ":" then p := seek t (p+1) e ["=",",",";"] true true
        assigned := v p == "="
        direct := ""
      else if !java && !member && named x && (y == "." || y == "=") then
        p := dotted t j
        if v p != "=" then
          i := p
          continue
        a := atT (p-1)
        assigned := true
        direct := ""
        if p > j+1 then
          let path := render t j (p-2)
          let proto := path.endsWith ".prototype"
          if proto then
            host := {path := left path ".prototype", kind := "class"}
            if !out.any (fun r => r.name == host.path && r.k == "c") then
              out := out.push (tag host.path a.ln "c")
            meth := true
          else if path == "this" then
            if sc.kind != "class" then
              i := seek t (p+1) e [";"] true
              continue
            meth := true
          else host := {path, kind := "variable"}
      else if member && !java then
        if x == "[" then
          a := {a with x := render t j (nxt t j)}
          p := nxt t j
        if ts && ["?", "!"].contains (v p) then p := p+1
        if ts then p := generic t p
        if ts && v p == ":" then p := seek t (p+1) e ["=",",",";"] true true
        assigned := v p == "=" || (js && v p == ":")
        direct := ""
      let mut rhs := p
      if assigned then
        rhs := p+1
        if v rhs == "async" then rhs := rhs+1
        direct := v rhs
        p := rhs+1
      let classLike := direct == "class" || (!js && ["interface","enum"].contains direct) ||
        (java && ["record","annotation"].contains direct) || (ts && ["namespace","module"].contains direct)
      if classLike && (!assigned || js) then
        if !assigned then
          a := atT p
          p := dotted t p
          if v (p-2) == "." then a := {a with x := render t (j+1) p}
        else if named (v p) && v p != "extends" then p := p+1
        p := generic t p
        if v p == "(" then p := nxt t p
        let z := seek t p e ["{",";"]
        if v z != "{" || a.x == "{" then
          i := j+1
          continue
        let kind := if direct == "module" then "namespace" else if direct == "record" then "class" else direct
        let k := match kind with
          | "interface" => "i"
          | "enum" => "g"
          | "namespace" => "n"
          | "annotation" => "a"
          | _ => "c"
        let last := nxt t z
        let base := if java then jtag sc a k acc mode (atT (last-1)) else emit host a k
        out := out.push {base with inherits := parents t p z}
        out := out ++ sub (z+1) (last-1) (inside host a kind)
        i := last
        continue
      if java then
        let (tags, last, body) := javaDecl t sc j e acc mode
        out := out ++ tags
        if let some z := body then out := out ++ sub (z+1) (last-1) {sc with localBody := true}
        i := last
        continue
      if ts && !member && x == "type" && named y then
        out := out.push (emit sc (atT (j+1)) "a")
        i := seek t (j+2) e [";"] true true
        continue

      if !member && !assigned && decl == "" && direct != "function" then
        i := nxt t j
        continue
      let access := if ts && member then (if acc == "" then "public" else acc) else ""
      let mut gen := mode == "*"
      let fn := direct == "function" && (!assigned || js)
      if fn then
        if v p == "*" then
          gen := true
          p := p+1
        if named (v p) then
          if !assigned then a := atT p
          p := p+1
        else if !assigned then
          i := j+1
          continue
        if ts then p := generic t p
      else if assigned then p := rhs
      let q := nxt t p
      let arrow := assigned && js && v q == "=>"
      if js && member && sc.kind == "class" && (assigned || v p != "(") then
        if named a.x then
          let name := if a.x.startsWith "#" then drop a.x 1 else a.x
          out := out.push (emit sc {a with x := name} "M")
        i := if assigned then seek t rhs e [";"] true else max (j+1) p
        continue
      if obj && arrow then break
      if arrow || (v p == "(" && (fn || (member && !assigned))) then
        let mut z := if arrow then q+1 else q
        if ts && v z == ":" then z := seek t (z+1) e ["{",";",","] true true
        let body := v z == "{" && z < e
        let last := if body then nxt t z else if arrow then seek t z e [",",";"] true else z
        let mut kind := if meth then "method" else "function"
        let mut k := if meth then "m" else "f"
        if js && mode == "get" then
          kind := "getter"
          k := "G"
        else if js && mode == "set" then
          kind := "setter"
          k := "S"
        else if gen && !meth then
          kind := "generator"
          k := if ts then "G" else "g"
        else if js && !meth && !arrow && body then
          for h in [z+1:last-1] do
            if v h == "this" && v (h+1) == "." && v (h+3) == "=" then
              kind := "class"
              k := "c"
              break
        let sig := if ts then "" else if v p == "(" then render t p q true else "(" ++ v p ++ ")"
        let inner := {inside host a kind with localBody := kind == "class"}
        let ac := if js && a.x.startsWith "#" then "private" else access
        let props := if js && v i == "static" then [("properties","static")] else []
        out := out.push {emit host a k with signature := sig, access := ac, fields := props}
        if assigned && fn && named (v (rhs+1)) then
          out := out.push {emit sc (atT (rhs+1)) k with signature := sig}
        if ts && body then out := out ++ params t sc inner (p+1) (q-1)
        if body then out := out ++ sub (z+1) (last-1) inner
        i := last
      else if js && assigned && v rhs == "{" then
        let last := nxt t rhs
        if !member && decl == "" && host.path != "" && a.x != "prototype" then
          a := {a with x := joinScope host.path a.x}
          host := sc
          meth := true
        let k := if meth then "p" else "v"
        let inner := if a.x == "prototype" then {host with kind := "class"}
          else inside host a (if meth then "property" else "variable")
        out := out ++ sub (rhs+1) (last-1) inner
        if a.x != "prototype" then out := out.push (emit host a k)
        i := last
      else
        if js && !member && decl == "" then
          i := seek t rhs e [",",";"] true
          continue
        let k := if meth then "p" else if ts && nested sc then "l"
          else if decl == "const" then "C" else "v"
        if a.x == "{" || a.x == "[" then
          let mut n := j + (if x == a.x then 1 else 2)
          for _ in [n:p] do
            if n >= p-1 then break
            if v (n+1) == ":" then n := n+2
            if v n == "..." then n := n+1
            if named (v n) then out := out.push (emit host (atT n) k)
            n := seek t n (p-1) [","] + 1
        else if (named a.x || a.x != key a.x || a.x.startsWith "[") &&
            (meth || (!nested sc && !sc.localBody) || ts) then
          out := out.push {emit host a k with access}
        if assigned then i := seek t rhs e [",",";"] true ts
        else i := max p (j+1)
      if v i == "," then binding := decl
    return out

def parse (s : Src) : List Tag :=
  if ["JavaScript","TypeScript","Java"].contains s.lang then
    let t := lex s
    (walk t s.lang (t.size+1) 0 t.size {}).toList
  else []

end Tags.Web
