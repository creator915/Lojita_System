import Tags.Types
namespace Tags.Script
open Tags.Types

def token (s extra : String) : String :=
  String.ofList (s.toList.takeWhile fun c => isIdent c || extra.contains c)

def sexp (lang l : String) (n : Nat) : Tag := Id.run do
  let body := unlead (drop l 1)
  let op := (words body).headD ""
  let key := op.toLower
  let name := ((drop body op.length).splitToList
    (fun c => c.isWhitespace || "()'".contains c)).filter (· != "")
  let table := if lang == "EmacsLisp" then
      [("defcustom","C"),("define-derived-mode","D"),("defgroup","G"),("defface","H"),
       ("define-minor-mode","M"),("deftheme","T"),("defvaralias","V"),("defalias","a"),
       ("defconst","c"),("define-error","e"),("define-inline","i"),("defsubst","s"),
       ("defvar-local","v"),("cl-defun","f"),("cl-defmacro","m")]
    else [("defclass","C"),("defgeneric","G"),("defmethod","M"),("defconstant","c"),
          ("defparameter","p"),("defstruct","s"),("deftype","t")]
  let k := if lang == "Scheme" then
      if key == "set!" then "s" else if key == "define" then "f" else ""
    else ((table ++ [("defun","f"),("defmacro","m"),("defvar","v")]).lookup key).getD ""
  return tag (name.headD "") n (if k == "" && key.startsWith "def" then "Y" else k)

def sig (s : String) : String :=
  if s.contains '(' then "(" ++ left (right s "(") ")" ++ ")" else ""

def parse (s : Src) : List Tag := Id.run do
  let mut out : Array Tag := #[]
  let mut pkg := ""
  let mut pod := false
  let mut stack : List (String × String) := []
  let mut vim : List Nat := []
  let mut rf : List (Nat × String × Nat) := []
  let mut depth := 0
  for i in [:s.lines.size] do
    let n := i+1
    let raw := s.line n
    let l := trim raw
    if l.isEmpty then continue
    let w := (words l).headD ""
    let kw := w.toLower
    let r := unlead (drop l w.length)
    let a := ident r
    match s.lang with
    | "Lisp" | "EmacsLisp" | "Scheme" =>
      if l.startsWith "(" then out := out.push (sexp s.lang l n)
    | "Awk" =>
      if ["function","func"].contains w then out := out.push (tag a n "f")
    | "Pascal" =>
      if ["function","procedure"].contains kw then
        let ret := ident (right (if r.contains ')' then right r ")" else r) ":")
        out := out.push { tag (token r ".") n (if kw == "function" then "f" else "p") with
          signature := sig r, typeref := if ret == "" then "" else "typename:" ++ ret }
    | "Perl" =>
      if l.startsWith "=" then pod := w != "=cut"
      if pod then continue
      if ["__END__","__DATA__"].contains w then break
      let name := token r ":"
      let q := if pkg == "" then none else some (pkg ++ "::" ++ name)
      if w == "package" then
        pkg := name
        out := out.push (tag name n "p")
      else if w == "use" || w == "no" then
        if !((name.toList.headD ' ').isDigit) then
          out := out.push { tag name n "M" with role := if w == "use" then "used" else "unused" }
        if name == "constant" then
          let c := ident (drop r name.length)
          out := out.push { tag c n "c" with qual := if pkg == "" then none else some (pkg ++ "::" ++ c) }
      else if w == "sub" then
        let decl := (left l "#").contains ';' && !l.contains '{'
        out := out.push { tag name n (if decl then "d" else "s") with qual := q }
      else if w == "format" then out := out.push (tag name n "f")
      else if w.endsWith ":" && !w.contains "::" then out := out.push (tag (ident w) n "l")
    | "Haskell" =>
      if w == "module" then out := out.push (tag (token r ".") n "m")
      else if ["type","data","newtype"].contains w || w == "|" || w == "=" then
        if w != "|" && w != "=" then out := out.push (tag a n "t")
        if w != "type" then
          for part in (if w == "|" then r else right l "=").splitOn "|" do
            let c := token (trim part) "'"
            if (c.toList.headD ' ').isUpper then out := out.push (tag c n "c")
      else if raw == unlead raw && (w.toList.headD ' ').isLower &&
          (left l "--").contains '=' && !l.contains "::" && w != "import" then
        out := out.push (tag (token w "'") n "f")
    | "Vim" =>
      let cmd := left w "!"
      let name := token r ":.#<>"
      if cmd.startsWith "fun" || cmd == "def" then
        vim := out.size :: vim
        out := out.push { tag name n "f" with signature := sig r }
      else if cmd.startsWith "endf" || cmd == "enddef" then
        if let j :: js := vim then
          out := out.modify j fun t => { t with endLine := n }
          vim := js
      else if ["let","var","const","final","class","augroup"].contains cmd && name.toLower != "end" then
        let k := match cmd with
          | "class" => "k"
          | "augroup" => "a"
          | "const" | "final" => "C"
          | _ => "v"
        out := out.push (tag name n k)
      else if cmd.startsWith "com" || (cmd.endsWith "map" && !cmd.contains "unmap") then
        let args := (words r).dropWhile fun x => x.startsWith "-" ||
          ["<silent>","<buffer>","<expr>","<unique>","<script>","<nowait>"].contains x.toLower
        out := out.push (tag (args.headD "") n (if cmd.startsWith "com" then "c" else "m"))
    | "R" =>
      if l.startsWith "#" then continue
      let code := left l "#"
      let sc := (rf.headD (0,"",0)).2.1
      let withScope := fun (t : Tag) => if sc == "" then t else
        { t with scope := sc, scopeKind := "function", qual := some "" }
      let x := token l "."
      let rest := trim (drop code x.length)
      if ["library","require","source"].contains x && rest.startsWith "(" then
        let path := trim (left (left (right rest "(") ")") ",")
        let ref := (path.replace "\"" "").replace "'" ""
        out := out.push { tag ref n (if x == "source" then "s" else "l") with role := x }
      else if x != "" && (rest.startsWith "<-" || (rest.startsWith "=" && !rest.startsWith "==")) then
        let rhs := trim (drop rest (if rest.startsWith "=" then 1 else 2))
        let call := trim (left rhs "(")
        if call == "function" then
          let args := (left (right rhs "(") ")").splitOn "," |>.filter (trim · != "")
          let norm := args.map fun arg => String.intercalate " = " ((arg.splitOn "=").map trim)
          rf := (out.size,x,depth) :: rf
          out := out.push (withScope { tag x n "f" with signature := "(" ++ String.intercalate ", " norm ++ ")" })
          for arg in args do
            out := out.push { tag (token (trim arg) ".") n "z" with scope := x, scopeKind := "function", qual := some "" }
        else
          let k := match call with
            | "list" => "L"
            | "c" => "c"
            | "data.frame" => "d"
            | _ => if sc == "" then "g" else "v"
          out := out.push (withScope { tag x n k with endLine := n })
      for c in code.toList do
        if c == '{' then depth := depth+1
        if c == '}' then depth := depth-1
      if let (j,_,d) :: fs := rf then
        if depth <= d then
          out := out.modify j fun t => { t with endLine := n }
          rf := fs
    | "Fortran" =>
      let code := trim (left l "!")
      let (sc,sk) := stack.headD ("","")
      let withScope := fun (t : Tag) => { t with scope := sc, scopeKind := sk }
      let ws := (words code).dropWhile fun x =>
        ["recursive","pure","elemental","impure","module"].contains x.toLower &&
        (code.toLower.contains "function " || code.toLower.contains "subroutine ")
      let op := (ws.headD "").toLower
      let rest := String.intercalate " " ws.tail
      if op == "end" || ["endmodule","endprogram","endfunction","endsubroutine","endtype","endinterface"].contains op then
        if op != "end" || rest == "" || ["module","program","function","subroutine","type","interface","submodule"].contains a.toLower then
          stack := stack.tail
      else if op != "module" || !rest.toLower.startsWith "procedure" then
        let fn := code.toLower.contains " function "
        let key := if fn then "function" else op
        let k := match key with
          | "program" => "p"
          | "module" => "m"
          | "interface" => "i"
          | "function" => "f"
          | "subroutine" => "s"
          | "type" | "type," => if rest.startsWith "(" then "" else "t"
          | _ => ""
        if k != "" then
          let body := if fn then String.intercalate " " ((ws.dropWhile (·.toLower != "function")).drop 1)
            else if rest.contains "::" then trim (right rest "::") else rest
          let name := ident body
          let proc := k == "s" || k == "f"
          out := out.push (withScope { tag name n k with truncate := proc, signature := if proc then sig body else "" })
          stack := (name,if k == "t" then "type" else key) :: stack
        else if ["real","integer","character","logical","type","complex","double"].contains (ident op) then
          let vars := if code.contains "::" then right code "::" else rest
          let vk := if sk == "type" then "k" else if ["function","subroutine"].contains sk then "L" else "v"
          for v in vars.splitOn "," do
            out := out.push (withScope (tag (ident v) n vk))
    | _ => pure ()
  return out.toList.filter fun t => t.k != "" && t.name != ""

end Tags.Script
