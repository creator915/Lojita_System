import Std
import Ag.Syntax
import Ag.Grammar
namespace Ag.Formats
open Ag.Syntax Ag.Grammar

def dataAt (b : ByteArray) (a z : Pos) := (String.fromUTF8? (b.extract a.byte z.byte)).getD ""
def spanAtom (b : ByteArray) (k : String) (xs : List N) (named := true) :=
  let d := node k xs
  tok k (dataAt b d.a d.b) named d.a d.b

def endAt (n : N) (stop : Pos) : N := .mk {n.d with b := stop} n.cs

def splitWhen (f : N → N → Bool) (xs : List N) : List (List N) :=
  let (out,curr) := xs.foldl (fun (st : List (List N) × List N) n =>
    if st.2.head?.any (fun prev => f prev n) then (st.2.reverse::st.1,[n])
    else (st.1,n::st.2)) ([],[])
  (if curr.isEmpty then out else curr.reverse :: out).reverse

def words (xs : List N) := splitWhen (fun a b => a.b.byte < b.a.byte) xs
def lines (xs : List N) := splitWhen (fun a b => a.b.row < b.a.row) xs

def mapDelim (endOf : N → Bool) (f : List N → N) (xs : List N) : List N :=
  let (out,cur) := xs.foldl (fun (st : List N × List N) n =>
    if endOf n then (f (n::st.2).reverse :: st.1,[]) else (st.1,n :: st.2)) ([],[])
  (if cur.isEmpty then out else f cur.reverse :: out).reverse

def yamlFlow (fuel : Nat) (b : ByteArray) (xs : List N) : N :=
  let h := xs.headD default
  let simple := fun _ =>
    let leaf := spanAtom b "string_scalar" xs
    let v := leaf.v.toLower
    let k := if ["true","false"].contains v then "boolean_scalar"
      else if ["null","~"].contains v then "null_scalar"
      else if v.toInt?.isSome then "integer_scalar"
      else if h.k == "number" && v.contains '.' then "float_scalar" else "string_scalar"
    node "plain_scalar" [leaf.asKind k]
  let form := match fuel with
    | 0 => simple ()
    | d+1 =>
      if xs.length == 1 && (h.group "[" || h.group "{") then
        let mp := h.group "{"
        let split := fun (seg : List N) =>
          let (key,val) := upto (·.v == ":") seg
          if seg.isEmpty then [] else if mp && !val.isEmpty then [node "flow_pair"
            ([yamlFlow d b key, val.head!] ++ (if val.tail!.isEmpty then [] else [yamlFlow d b val.tail!]))]
          else [yamlFlow d b seg]
        wrap (if mp then "flow_mapping" else "flow_sequence") h (pieces (·.v == ",") split (inner h))
      else if xs.length == 1 && h.k == "string_literal" then
        let isSingle := (h.cs.headD default).v == "'"
        .mk {h.d with k := if isSingle then "single_quote_scalar" else "double_quote_scalar"}
          (h.cs.filter (fun n => !n.named || n.k == "escape_sequence"))
      else simple ()
  node "flow_node" [form]

def yamlGroups (col : Nat) : List (List N) → List (List (List N))
  | xs =>
    let (out,cur) := xs.foldl (fun (st : List (List (List N)) × List (List N)) row =>
      if !st.2.isEmpty && (row.headD default).a.col <= col then (st.2.reverse::st.1,[row])
      else (st.1,row::st.2)) ([],[])
    (if cur.isEmpty then out else cur.reverse :: out).reverse

def yamlValue (fuel : Nat) (b : ByteArray) (rows : List (List N)) (stop : Pos) : N :=
  let headRow := rows.headD []
  let h := headRow.headD default
  let seq := h.v == "-"
  match fuel with
  | 0 => yamlFlow 4 b headRow
  | d+1 =>
    if !seq && !headRow.any (·.v == ":") then yamlFlow (fuel+3) b rows.flatten
    else
      let groups := yamlGroups h.a.col rows
      let items := groups.zipIdx.map fun (g,i) =>
        let row := g.headD []
        let tailRows := g.drop 1
        let (key,val) := if seq then ([],row) else upto (·.v == ":") row
        let marker := val.take 1
        let first := val.drop 1
        let contents := (if first.isEmpty then [] else [first]) ++ tailRows
        let terminal := if i+1 == groups.length then stop else ((g.getLastD []).getLastD default).b
        let children := if contents.isEmpty then [] else if first.head?.any (fun n => ["|",">"].contains n.v) then
             [endAt (node "block_node" [endAt (node "block_scalar" [first.head!]) terminal]) terminal]
           else [yamlValue d b contents terminal]
        node (if seq then "block_sequence_item" else "block_mapping_pair")
          ((if key.isEmpty then [] else [yamlFlow fuel b key]) ++ marker ++ children)
      node "block_node" [endAt (node (if seq then "block_sequence" else "block_mapping") items) stop]

def yamlDocs (b : ByteArray) (xs : List N) (endPos : Pos) : List N :=
  let rs := lines xs
  let marker := fun (row : List N) => (spanAtom b "---" row).v == "---"
  let (docs,tailRows) := rs.foldl (fun (st : List (List (List N)) × List (List N)) line =>
    if marker line && !st.2.isEmpty then (st.2.reverse::st.1,[line]) else (st.1,line::st.2)) ([],[])
  let ds := (if tailRows.isEmpty then docs else tailRows.reverse :: docs).reverse
  ds.zipIdx.map fun (doc,i) =>
    let first := doc.headD []
    let (headN,body) := if marker first then ([spanAtom b "---" first false],doc.drop 1) else ([],doc)
    let stop := if i+1 == ds.length then endPos else ((doc.getLastD []).getLastD default).b
    node "document" (headN ++ if body.isEmpty then [] else [yamlValue (xs.length+8) b body stop])

def cssSelector (fuel : Nat) (b : ByteArray) (xs : List N) : N :=
  match fuel with
  | 0 => spanAtom b "tag_name" xs
  | d+1 =>
    let (a,bb) := upto (fun n => ["+","~",">"].contains n.v) xs
    if !bb.isEmpty && !a.isEmpty then
      let op := bb.head!
      node (if op.v == ">" then "child_selector" else if op.v == "+" then "adjacent_sibling_selector" else "sibling_selector")
        [cssSelector d b a,op,cssSelector d b (bb.drop 1)]
    else
      let ws := words xs
      let (endRev,sepR) := upto (fun n => [".","#",":","::"].contains n.v) xs.reverse
      if ws.length > 1 then
        node "descendant_selector" [cssSelector d b ws.dropLast.flatten, cssSelector d b ws.getLast!]
      else if !sepR.isEmpty && !endRev.isEmpty then
        let op := sepR.head!
        let old := sepR.tail!.reverse
        let field := endRev.reverse
        let suffixN := if op.v == "#" then spanAtom b "id_name" field
                       else node "class_name" [spanAtom b "identifier" field]
        let k := if op.v == "#" then "id_selector" else if op.v == "." then "class_selector"
          else if op.v == ":" then "pseudo_class_selector" else "pseudo_element_selector"
        node k ((if old.isEmpty then [] else [cssSelector d b old]) ++ [op,suffixN])
      else if xs.length == 1 && xs.head!.v == "*" then node "universal_selector" [xs.head!]
      else spanAtom b "tag_name" xs

def cssValue (fuel : Nat) (b : ByteArray) (xs : List N) : N :=
  let a := xs.headD default
  let z := xs.getLastD default
  let whole := spanAtom b "plain_value" xs
  match fuel with
  | 0 => whole
  | d+1 =>
    if a.v == "#" then .mk {whole.d with k := "color_value", v := ""} [a]
    else if whole.v == "!important" then whole.asKind "important"
    else if z.group "(" && xs.length > 1 then
      node "call_expression" [spanAtom b "function_name" xs.dropLast,wrap "arguments" z
        (pieces (·.v == ",") (fun vals => (words vals).map (cssValue d b)) (inner z))]
    else if a.k == "number" || a.v == "-" && xs[1]?.any (·.k == "number") then
      let (val,unit) := whole.v.toList.span (fun c => c.isDigit || c == '.' || c == '-')
      let k := if val.contains '.' then "float_value" else "integer_value"
      if unit.isEmpty then whole.asKind k else
        .mk {whole.d with k, v := ""} [atom "unit" unit true (move whole.a val)]
    else if a.k == "string_literal" then
      .mk {a.d with k := "string_value"} (a.cs.map fun n => if n.named then n.asKind "string_content" else n)
    else whole

def cssDecl (fuel : Nat) (b : ByteArray) (xs : List N) : N :=
  let (ids,val) := upto (·.v == ":") xs
  let endSemi := (val.getLastD default).v == ";"
  if val.isEmpty then spanAtom b "plain_value" xs
  else node "declaration" ([spanAtom b "property_name" ids,val.head!] ++
      (words (if endSemi then val.tail!.dropLast else val.tail!)).map (cssValue fuel b) ++
      (if endSemi then val.getLast?.toList else []))

def cssRules (fuel : Nat) (b : ByteArray) (xs : List N) : List N :=
  mapDelim (·.group "{") (fun group =>
    let g := group.getLastD default
    if !g.group "{" then node "ERROR" [cssSelector fuel b group] else
    let sels := pieces (·.v == ",") (fun seg => if seg.isEmpty then [] else [cssSelector fuel b seg]) group.dropLast
    node "rule_set" [node "selectors" sels,wrap "block" g (mapDelim (·.v == ";") (cssDecl fuel b) (inner g))]) xs

def expansion (v : List Char) (p : Pos) : N :=
  let op := atom "$" ['$'] false p
  node "simple_expansion" [op,atom (if v == ['$'] || v == ['?'] then "special_variable_name" else "variable_name") v true op.b]

def shParts (fuel : Nat) (q : Bool) (cs : List Char) (p : Pos) : List N :=
  match fuel,cs with
  | 0,_ | _,[] => []
  | d+1,'$'::t =>
    let (v,rest) := if t.head? == some '$' || t.head? == some '?' then (t.take 1,t.drop 1)
      else t.span (fun c => c.isAlphanum || c == '_')
    if v.isEmpty then atom (if q then "string_content" else "word") ['$'] true p :: shParts d q t (bump p '$')
    else let n := expansion v p
         n :: shParts d q rest n.b
  | d+1,c::t =>
    let (more,rem) := t.span (· != '$')
    let n := atom (if q then "string_content" else "word") (c::more) true p
    n :: shParts d q rem n.b

def shellPiece (b : ByteArray) (xs : List N) : N :=
  let n := spanAtom b "word" xs
  let a := xs.headD default
  if n.v.startsWith "'" && n.v.endsWith "'" then n.asKind "raw_string"
  else if n.v.startsWith "\"" && n.v.endsWith "\"" then
    let opener := atom "\"" ['"'] false n.a
    let cs := n.v.toList.tail!.dropLast
    node "string" ([opener] ++ shParts (cs.length+1) true cs opener.b ++ [atom "\"" ['"'] false (move opener.b cs)])
  else if a.v == "$" && xs[1]?.any (·.group "{") then
    let g := xs[1]!
    node "expansion" ([tok "${" "${" false a.a (g.cs.headD default).b] ++ [(spanAtom b "variable_name" (inner g)),g.cs.getLast!])
  else if n.v.startsWith "$" || n.v.contains '$' then
    let parts := shParts (n.v.length+1) false n.v.toList n.a
    if parts.length == 1 then parts.head! else node "concatenation" parts
  else if n.v.toInt?.isSome then n.asKind "number" else n

def shellTree (fuel : Nat) (b : ByteArray) (xs : List N) : N :=
  match fuel with
  | 0 => spanAtom b "word" xs
  | d+1 =>
    let (left,lst) := upto (fun n => ["&&","||"].contains n.v) xs
    let (cmd,pipeTail) := upto (·.v == "|") xs
    let (before,redir) := upto (fun n => [">","<",">>"].contains n.v) xs
    if !lst.isEmpty then node "list" [shellTree d b left,lst.head!,shellTree d b (lst.drop 1)]
    else if !pipeTail.isEmpty then node "pipeline" (pieces (·.v == "|") (fun v => if v.isEmpty then [] else [shellTree d b v]) xs)
    else if !redir.isEmpty then
      let fd := before.getLastD default
      let hasFd := fd.k == "number" && fd.b.byte == redir.head!.a.byte
      let dest := if redir.tail!.isEmpty then [] else [shellPiece b redir.tail!]
      node "redirected_statement" [shellTree d b (if hasFd then before.dropLast else before),node "file_redirect"
        ((if hasFd then [fd.asKind "file_descriptor"] else []) ++ [redir.head!] ++ dest)]
    else
      let ws := words xs
      let val := fun (word : List N) =>
        if word.head?.any (·.v == "$") && word[1]?.any (·.group "(") then
          let a := word.head!
          let g := word[1]!
          node "command_substitution" [tok "$(" "$(" false a.a (g.cs.headD default).b,shellTree d b (inner g),g.cs.getLast!]
        else shellPiece b word
      let assignment := fun (word : List N) =>
        let (vars,rhs) := upto (·.v == "=") word
        node "variable_assignment" ([spanAtom b "variable_name" vars] ++ rhs.take 1 ++ (if rhs.length > 1 then [val rhs.tail!] else []))
      let (prefixes,cmds) := ws.span (fun word =>
        let nm := (word.headD default).v.toList
        word[1]?.any (·.v == "=") && ((nm.headD ' ').isAlpha || nm.head? == some '_') &&
          nm.all (fun c => c.isAlphanum || c == '_'))
      if cmds.isEmpty && prefixes.length == 1 then assignment prefixes.head!
      else node "command" (prefixes.map assignment ++ (cmds.take 1).map (fun word => node "command_name" [val word]) ++ (cmds.drop 1).map val)

def shellCmds (fuel : Nat) (b : ByteArray) (xs : List N) : List N :=
  (lines xs).flatMap fun row =>
    pieces (·.v == ";") (fun part => if part.isEmpty then [] else [shellTree fuel b part]) row

end Ag.Formats
