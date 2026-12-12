import Tags.Types
namespace Tags.Build
open Tags.Types

def atW (ws : List String) (i : Nat) := ws[i]?.getD ""
def clean (x : String) := x.replace "\"" ""

def finish (ts : Array Tag) (i n : Nat) :=
  ts.modify i fun t => { t with endLine := n }

def proto (s : Src) : List Tag := Id.run do
  let mut ts : Array Tag := #[]
  let mut stack : List (String × String × Nat) := []
  let mut pending := ""
  let mut block := false
  let mut quote := false
  for i in [:s.lines.size] do
    let mut prev := ' '
    for c in (s.line (i+1)).toList do
      if block then
        if prev == '*' && c == '/' then block := false
      else if c == '"' then quote := !quote
      else if !quote then
        if prev == '/' && (c == '/' || c == '*') then
          pending := (pending.dropEnd 1).toString
          if c == '/' then break
          block := true
        else if ['{','}',';'].contains c then
          let ws := words (((pending.replace "(" " ").replace ")" " ").replace "=" " ")
          pending := ""
          let ws := if ["optional","required","repeated"].contains (atW ws 0) then ws.drop 1 else ws
          let a := atW ws 0
          let b := atW ws 1
          let (sc,sk,idx) := stack.headD ("","",0)
          let (k,kind) := ([("package","p"),("message","m"),("enum","g"),
             ("group","G"),("oneof","o"),("service","s"),("rpc","r")].lookup a |>.getD "", a)
          let mut t := tag b (i+1) k
          if a == "rpc" then
            let args := ws.filter (· != "stream")
            t := { t with signature := atW args 2, typeref := "typename:" ++ atW args 4 }
          else if k == "" && !["option","reserved","extensions","extend"].contains a then
            if sk == "enum" && b != "" then t := tag a (i+1) "e"
            else if ["message","group","oneof"].contains sk && b != "" then
              let ty := if a.startsWith "map<" then left (String.intercalate "" ws) ">" ++ ">" else a
              let nm := if a.startsWith "map<" then ident (right (String.intercalate " " ws) ">") else b
              t := { tag nm (i+1) "f" with typeref := "typename:" ++ ty }
          if c == '}' then
            if sk != "" then ts := finish ts idx (i+1)
            stack := stack.drop 1
          else
            if c == '{' || a == "package" then
              stack := (if k == "" then ("","",0) else (joinScope sc b,kind,ts.size)) :: stack
            if t.k != "" && t.name != "" then
              ts := ts.push { t with scope := sc, scopeKind := sk, qual := some "" }
        else pending := pending.push c
      prev := c
    pending := pending.push ' '
  return ts.toList

def heads := ["part","chapter","section","subsection","subsubsection","paragraph","subparagraph"]
def levels := ["p","c","s","u","b","P","G"]
def adKinds := ["chapter","section","subsection","subsubsection","l4subsection","l5subsection"]

def heading (parents : List (Nat × String × String)) (n depth : Nat)
    (name : String) (ad : Bool) :=
  let ps := parents.dropWhile (fun p => p.1 >= depth)
  let (_,sc,sk) := ps.headD (0,"","")
  let k := atW (if ad then ["c","s","S","t","T","u"] else levels) depth
  let kind := atW (if ad then adKinds else heads) depth
  ({ tag name n k with scope := sc, scopeKind := sk, qual := some "" },
    (depth,name,kind) :: ps)

def propertyKey (x : String) : String := Id.run do
  let mut key := ""
  let mut esc := false
  for c in x.toList do
    if !esc && (c.isWhitespace || c == '=' || c == ':') then break
    esc := !esc && c == '\\'
    key := key.push c
  return key

def parse (s : Src) : List Tag := Id.run do
  if s.lang == "Protobuf" then return proto s
  let mut ts : Array Tag := #[]
  let mut ps := []
  let mut parent := ("","")
  let mut depth := 0
  let mut cont := false
  let mut fn := []
  let mut cmd := ""
  for i in [:s.lines.size] do
    let n := i+1
    let raw := s.line n
    let x := trim raw
    let mut t := tag "" n ""
    match s.lang with
    | "JavaProperties" =>
      if !cont && !x.startsWith "#" && !x.startsWith "!" then
        t := tag (propertyKey x) n "k"
      cont := (raw.toList.reverse.takeWhile (· == '\\')).length % 2 == 1 &&
        (cont || (!x.startsWith "#" && !x.startsWith "!"))
    | "Diff" =>
      let path := atW (words x) 1
      if raw.startsWith "--- " then
        let del := (s.line (n+1)).startsWith "+++ /dev/null"
        if path != "/dev/null" then
          parent := (path, if del then "deletedFile" else "modifiedFile")
          t := tag path n (if del then "d" else "m")
      else if raw.startsWith "+++ " && i > 0 && (s.line i).startsWith "--- /dev/null" then
        parent := (path,"newFile")
        t := tag path n "n"
      else if raw.startsWith "@@ " then
        t := { tag (trim (left (drop x 2) "@@")) n "h" with
                scope := parent.1, scopeKind := parent.2, qual := some "" }
    | "CMake" =>
      let line := trim (left x "#")
      if cmd == "" && line.contains '(' then cmd := (trim (left line "(")).toLower
      let args := trim (left (if line.contains '(' then right line "(" else line) ")")
      if cmd == "endfunction" then
        if let j :: js := fn then
          ts := finish ts j n
          fn := js
      let k := ([("project","p"),("set","v"),("option","D"),("macro","m"),
        ("function","f"),("add_library","t"),("add_executable","t"),("add_custom_target","t")].lookup cmd).getD ""
      let name := if args.startsWith "\"" then left (drop args 1) "\"" else atW (words args) 0
      if name != "" && k != "" && !line.startsWith ")" then
        if k == "f" then fn := ts.size :: fn
        t := tag name n k
      if args != "" || line.contains ')' then cmd := ""
    | "Terraform" =>
      let line := trim (left (left x "//") "#")
      let ws := words (clean (left line "{"))
      let a := atW ws 0
      if depth == 0 then
        let k := ([("variable","v"),("resource","r"),("output","o"),("module","m"),
                    ("data","d"),("provider","p")].lookup a).getD ""
        t := tag (atW ws (if k == "r" || k == "d" then 2 else 1)) n k
        cont := a == "locals"
      if cont && depth <= 1 && line.contains '=' then
        t := tag (trim (left (if depth == 0 then right line "{" else line) "=")) n "l"
      for c in line.toList do
        if c == '{' then depth := depth+1
        if c == '}' then depth := depth-1
    | "Org" =>
      let d := (raw.toList.takeWhile (· == '*')).length
      if d > 0 && (drop raw d).startsWith " " then
        t := tag (trim (drop raw d)) n (atW levels (d-1))
      else if x.startsWith "#+" && x.contains ':' then
        t := tag (left (drop x 2) ":") n "d"
    | "Asciidoc" =>
      let d := (x.toList.takeWhile (· == '=')).length
      let under := ["=","-","~","^","+"].idxOf (take x 1)
      let prev := trim (s.line i)
      if d > 0 && (drop x d).startsWith " " then
        let title := trim (drop x d)
        let tail := " " ++ take x d
        let name := if title.endsWith tail then trim (take title (title.length-d-1)) else title
        let h := heading ps n (d-1) name true
        t := h.1
        ps := h.2
      else if x.startsWith "[[" || x.startsWith "[#" then
        t := tag (left (left (drop x 2) "]") ",") n "a"
      else if under < 5 && i > 0 && prev != "" && x.length >= 2 &&
           x.toList.all (fun c => x.startsWith (String.singleton c)) &&
           x.length <= prev.length+2 && prev.length <= x.length+2 then
        let h := heading ps i under prev true
        t := h.1
        ps := h.2
    | "Tex" =>
      for part in (((left x "%").replace "{\\" "{⟪slash⟫").splitOn "\\").drop 1 do
        let a := ident part
        let d := heads.idxOf a
        let b := (trim (left (right part "{") "}")).replace "⟪slash⟫" "\\"
        let k := ([("label","l"),("bibitem","B"),("newcommand","C"),("renewcommand","C"),
          ("providecommand","C"),("newcounter","N"),("newenvironment","e"),("renewenvironment","e"),
          ("newtheorem","t"),("DeclareMathOperator","o"),("input","i"),("include","i")].lookup a).getD ""
        if d < heads.length && b != "" then
          let h := heading ps n d b false
          ts := ts.push h.1
          ps := h.2
        else if k != "" && b != "" then ts := ts.push (tag b n k)
    | _ => pure ()
    if t.name != "" && t.k != "" then ts := ts.push t
  return ts.toList
end Tags.Build
