import Std.Data.HashMap.Basic
import Srgn.Types
import Srgn.LangLex
import Srgn.LangModel
namespace Srgn.CRefine

open Srgn.Types Srgn.LangLex Srgn.LangModel

-- Nodes use character offsets, while all syntax decisions below use token indices.
private def starts (g : Grid) : Std.HashMap Nat Nat := Id.run do
  let mut m := {}
  for i in [0:g.n] do m := m.insert (g.t i).start i
  return m

private def prev (g : Grid) (past : Nat) : Nat := Id.run do
  for d in [0:past] do
    let i := past-1-d
    if !g.note i then return i
  return g.n

private def lim (g : Grid) (i : Nat) := g.mate (g.par i)

private def tagged (n : Node) (tag : String) : Node :=
  if n.tags.contains tag then n else {n with tags := tag :: n.tags}

private def untag (n : Node) (tag : String) : Node :=
  {n with tags := n.tags.filter (· != tag)}

private def nameType (ty : String) :=
  ["identifier","type_identifier","field_identifier"].contains ty

private abbrev Roles := Array String

private def retype (g : Grid) (r : Roles) (i : Nat) (n : Node) :=
  let ty := r[i]?.getD ""
  if ty.isEmpty || n.toSpan != g.sp i || !g.word i ||
      !(nameType n.typ || n.typ == "=Self") then n
  else
    let tags := n.tags.filter fun t => !["identifier","type-identifier"].contains t
    let m := {n with typ := ty, tags}
    if ty == "identifier" then tagged m "identifier"
    else if ty == "type_identifier" then tagged m "type-identifier"
    else m

-- Retyping can make a lexical leaf coincide with a structural name leaf. Union
-- their tags. Similarly, prefer to extend an existing item over adding a copy.
private def overlay (ns extra : Nodes) : Nodes := Id.run do
  let mut pos : Std.HashMap (Nat × Nat × String) Nat := {}
  let mut out : Nodes := #[]
  for i in [0:ns.size+extra.size] do
    let n := if i < ns.size then ns[i]?.getD default else extra[i-ns.size]?.getD default
    let k := (n.start,n.stop,n.typ)
    if i ≥ ns.size || nameType n.typ then
      if let some j := pos[k]? then
        let old := out[j]?.getD default
        let merged := n.tags.foldl tagged old
        out := out.setIfInBounds j {merged with
          label := if old.label.isEmpty then n.label else old.label
          fields := if old.fields.isEmpty then n.fields else old.fields}
        continue
    pos := pos.insert k out.size
    out := out.push n
  return out

-- Rust -----------------------------------------------------------------------

private def rsName (g : Grid) (i : Nat) :=
  let v := g.v i
  g.word i && (v == "Self" || !isKey "rust" v) &&
    !["str","bool","char","usize","isize","u8","u16","u32","u64","u128",
      "i8","i16","i32","i64","i128","f32","f64"].contains v

private def rsMark (g : Grid) (r : Roles) (i : Nat) (ty : String) :=
  if rsName g i then r.setIfInBounds i ty else r

private def rsMod (v : String) :=
  ["pub","async","const","extern","unsafe","default","auto"].contains v

-- Consume modifiers backwards, including the two non-word forms: pub(scope)
-- and extern "ABI". Attributes are siblings, never part of the item span.
private def rsHead (g : Grid) (i : Nat) : Nat × Bool := Id.run do
  let mut lo := i
  let mut uns := false
  for _ in [0:i] do
    let j := prev g lo
    if j ≥ lo then break
    let v := g.v j
    if rsMod v then
      lo := j
      uns := uns || v == "unsafe"
    else if g.k j == "str" && g.v (prev g j) == "extern" then lo := prev g j
    else if v == ")" && g.mate j < j && g.v (prev g (g.mate j)) == "pub" then
      lo := prev g (g.mate j)
    else break
  return (lo,uns)

-- In type lists commas/braces inside <...> are not field or item boundaries.
private def rsSep (g : Grid) (lo hi : Nat) (vs : List String) : Nat := Id.run do
  let mut depth := 0
  let mut i := lo
  for _ in [lo:hi] do
    if i ≥ hi then break
    let v := g.v i
    if depth == 0 && vs.contains v then return i
    if v == "<" then depth := depth+1
    if v == ">" then depth := depth-1
    i := g.after i
  return hi

private def rsIds (g : Grid) (r : Roles) (lo hi : Nat) : Roles := Id.run do
  let mut r := r
  for i in [lo:hi] do
    if g.v i != "Self" then r := rsMark g r i "identifier"
  return r

private def rsTypes (g : Grid) (r : Roles) (lo hi : Nat) : Roles := Id.run do
  let mut r := r
  let mut i := lo
  for _ in [lo:hi] do
    if i ≥ hi then break
    if g.v i == "{" then i := g.after i -- const argument expression, not a type
    else
      if rsName g i then
        let idPos := ["'","const"].contains (g.v (prev g i)) || g.v (g.nextCode (i+1)) == "::"
        r := r.setIfInBounds i (if idPos then "identifier" else "type_identifier")
      i := i+1
  return r

-- Index of a member after any leading attributes, trivia, and visibility.
private def rsMember (g : Grid) (lo hi : Nat) : Nat := Id.run do
  let mut i := g.nextCode lo
  for _ in [lo:hi] do
    if i ≥ hi then break
    let j := g.nextCode (i+1)
    if g.v i == "#" && g.v j == "[" then i := g.nextCode (g.after j)
    else if g.v i == "pub" then i := if g.v j == "(" then g.nextCode (g.after j) else j
    else break
  return i

private def rsFields (g : Grid) (r : Roles) (b e : Nat) : Roles := Id.run do
  let mut r := r
  let mut i := b+1
  for _ in [i:e] do
    if i ≥ e then break
    let z := rsSep g i e [","]
    let n := rsMember g i z
    let c := g.nextCode (n+1)
    if c < z && g.v c == ":" then
      r := rsMark g r n "field_identifier"
      r := rsTypes g r (c+1) z
    i := z+1
  return r

private def rsParams (g : Grid) (r : Roles) (b e : Nat) : Roles := Id.run do
  let mut r := r
  let mut i := b+1
  for _ in [i:e] do
    if i ≥ e then break
    let z := rsSep g i e [","]
    let c := g.findVal i z [":"]
    r := rsIds g r (rsMember g i c) c
    if c < z then r := rsTypes g r (c+1) z
    i := z+1
  return r

private structure RustInfo where
  roles : Roles
  body : Array String
  extra : Nodes := #[]

private def rsVariants (g : Grid) (st : RustInfo) (b e : Nat) : RustInfo := Id.run do
  let mut r := st.roles
  let mut bodies := st.body
  let mut i := b+1
  for _ in [i:e] do
    if i ≥ e then break
    let z := g.findVal i e [","]
    let n := rsMember g i z
    r := rsMark g r n "identifier"
    let p := g.nextCode (n+1)
    if g.mate p < z then
      if g.v p == "(" then r := rsTypes g r (p+1) (g.mate p)
      if g.v p == "{" then
        bodies := bodies.setIfInBounds p "fields"
        r := rsFields g r p (g.mate p)
    i := z+1
  return {st with roles := r, body := bodies}

private def rsItem (g : Grid) (st : RustInfo) (i : Nat) : RustInfo := Id.run do
  let w := g.v i
  let n := g.nextCode (i+1)
  if w != "impl" && !rsName g n then return st
  let b := rsSep g n (lim g i) ["{",";"]
  if b ≥ g.n || !["{",";"].contains (g.v b) then return st
  let hasBody := g.v b == "{" && g.mate b < g.n
  let (lo, uns) := rsHead g i
  let mut st := st
  if hasBody then
    st := {st with body := st.body.setIfInBounds b w}
    let tags := if uns && ["trait","impl","fn"].contains w then ["unsafe"]
                else if w == "fn" && lo == i then ["priv-fn"] else []
    if !tags.isEmpty then
      let ty := if w == "fn" then "function_item" else w ++ "_item"
      st := {st with extra := st.extra.push (node (g.cover lo (g.mate b)) ty tags (g.v n))}
  let mut r := st.roles
  if w == "fn" then
    r := rsMark g r n "identifier"
    let p := rsSep g (n+1) b ["("]
    if p < b && g.mate p < b then
      r := rsTypes g r (n+1) p
      r := rsParams g r p (g.mate p)
      r := rsTypes g r (g.after p) b
  else if w == "mod" then r := rsMark g r n "identifier"
  else
    r := rsTypes g r n b
    if hasBody && ["struct","union"].contains w then r := rsFields g r b (g.mate b)
  st := {st with roles := r}
  if hasBody && w == "enum" then st := rsVariants g st b (g.mate b)
  return st

-- Walk backwards over a turbofish without treating a balanced tuple, array,
-- or const-expression argument as part of the angle-bracket nesting.
private def rsTurbofish (g : Grid) (last : Nat) : Option Nat := Id.run do
  if g.v last != ">" then return none
  let mut depth := 1
  let mut k := last
  for _ in [0:last] do
    let j := prev g k
    if j ≥ k then break
    let v := g.v j
    if v == ">" then depth := depth+1
    if v == "<" then
      depth := depth-1
      if depth == 0 then return if g.v (prev g j) == "::" then some j else none
    if v == ";" || opening v then break
    k := g.before j
  return none

private def rsPathStart (g : Grid) (r : Roles) (n : Nat) : Roles × Nat := Id.run do
  let mut r := r
  let mut i := n
  for _ in [0:n] do
    let sep := prev g i
    if g.v sep != "::" then break
    let part := prev g sep
    if !g.word part then break
    if g.v part != "Self" then r := rsMark g r part "identifier"
    i := part
  return (r,i)

private def rsValuePath (g : Grid) (r : Roles) (lo hi : Nat) : Roles := Id.run do
  let mut r := r
  let mut i := g.nextCode lo
  for _ in [lo:hi] do
    if i ≥ hi then break
    if ["!","-","*","&","&&","mut","::"].contains (g.v i) then i := g.nextCode (i+1)
    else if g.word i then
      if g.v i != "Self" then r := rsMark g r i "identifier"
      let sep := g.nextCode (i+1)
      if g.v sep != "::" then break
      i := g.nextCode (sep+1)
    else break
  return r

-- A constructor's field list looks like an expression/path followed by braces.
-- Item/variant bodies have already been marked and never enter here. Require
-- actual field-list syntax rather than treating every colon in a block as a field.
private def rsInitializer (g : Grid) (r : Roles) (b e : Nat) : Roles := Id.run do
  let last := prev g b
  let angle := rsTurbofish g last
  let n := angle.elim last (fun op => prev g (prev g op))
  if !rsName g n then return r
  let (pathRoles, startPath) := rsPathStart g r n
  let first := rsMember g (b+1) e
  let endName := g.nextCode (first+1)
  if first < e && g.v first != ".." &&
      !(rsName g first && (endName == e || [":",","].contains (g.v endName))) then return r
  -- With one shorthand field (or none) the braces alone cannot distinguish
  -- a record from the block in "if x.ok && flag { value }".
  let context := g.v (prev g startPath)
  if (first ≥ e || endName == e) && g.v n != "Self" &&
      !["=","return","=>","{","(",",",":","[",";"].contains context then return r
  if ["if","while","in","match"].contains context then return r
  let mut r := rsMark g pathRoles n "type_identifier"
  if let some op := angle then r := rsTypes g r (op+1) last
  let mut j := b+1
  for _ in [j:e] do
    if j ≥ e then break
    let z := g.findVal j e [","]
    let k := rsMember g j z
    let c := g.nextCode (k+1)
    if c < z && g.v c == ":" then
      r := rsMark g r k "field_identifier"
      r := rsValuePath g r (c+1) z
    else if k < z && g.nextCode (k+1) ≥ z then r := rsMark g r k "identifier"
    j := z+1
  return r

private def rsScan (g : Grid) : RustInfo := Id.run do
  let mut st : RustInfo := ⟨Array.replicate g.n "", Array.replicate g.n "", #[]⟩
  let mut i := 0
  for _ in [0:g.n] do
    if i ≥ g.n then break
    if g.note i then
      i := i+1
      continue
    let w := g.v i
    let j := g.nextCode (i+1)
    if w == "use" then
      let z := g.findVal j (lim g i) [";"]
      st := {st with roles := rsIds g st.roles j z}
      i := z+1
      continue
    if w == "#" || w == "!" then
      let b := if w == "#" && g.v j == "!" then g.nextCode (j+1) else j
      if g.mate b < g.n && ((w == "#" && g.v b == "[") ||
          (w == "!" && opening (g.v b) && rsName g (prev g i))) then
        let r := if w == "!" then rsMark g st.roles (prev g i) "identifier" else st.roles
        st := {st with roles := rsIds g r (b+1) (g.mate b)}
        i := g.after b
        continue
    if ["struct","union","enum","trait","impl","fn","type","mod"].contains w then
      st := rsItem g st i
    else if w == "unsafe" && g.v j == "{" && g.mate j < g.n then
      let span := g.cover i (g.mate j)
      st := {st with extra := st.extra.push (node span "unsafe_block" ["unsafe"] "" [("body",g.cover j (g.mate j))])}
    else if w == "{" && (st.body[i]?.getD "").isEmpty && g.mate i < g.n then
      st := {st with roles := rsInitializer g st.roles i (g.mate i)}
    else if w == "let" then
      let stop := g.findVal j (lim g i) [";","="]
      let c := g.findVal j stop [":"]
      if rsName g j then st := {st with roles := rsMark g st.roles j "identifier"}
      if c < stop then st := {st with roles := rsTypes g st.roles (c+1) stop}
    else if w == "." && rsName g j then
      st := {st with roles := rsMark g st.roles j "field_identifier"}
    i := i+1
  return st

private def innerDoc (v : String) := v.startsWith "//!" || v.startsWith "/*!"

private def rsItemFollows (g : Grid) (lo : Nat) : Bool := Id.run do
  let mut j := lo
  for _ in [lo:g.n] do
    j := g.nextCode j
    let w := g.v j
    let k := g.nextCode (j+1)
    if w == "#" && g.v k == "[" then j := g.after k
    else if w == "pub" && g.v k == "(" then j := g.after k
    else if ["pub","async","unsafe","default","auto"].contains w then j := k
    else if w == "const" then
      if g.word k && !rsMod (g.v k) then return true
      j := k
    else return ["fn","mod","struct","trait","impl","enum","type","union","static",
      "extern","use","macro_rules"].contains w
  return false

private def rsDoc (g : Grid) (st : RustInfo) (i : Nat) : Bool := Id.run do
  let p := g.par i
  let owner := st.body[p]?.getD ""
  if innerDoc (g.v i) then
    if p < g.n && !["mod","trait","impl"].contains owner then return false
    -- Inner documentation must precede the owner's items, not follow an item.
    let mut k := i
    for _ in [0:i] do
      if k == 0 || k == p+1 then break
      let j := k-1
      if g.note j && (g.k j != "doc" || innerDoc (g.v j)) then k := j
      else if g.v j == "]" && g.v (prev g (g.mate j)) == "!" &&
          g.v (prev g (prev g (g.mate j))) == "#" then k := prev g (prev g (g.mate j))
      else return false
    return true
  if p ≥ g.n || ["mod","trait","impl","struct","enum","union","fields"].contains owner then
    return true
  -- In code, a doc-shaped comment can still precede a nested item. An
  -- unattached block of comments in a function is ordinary commentary.
  return rsItemFollows g (i+1)

private def rust (g : Grid) (ns : Nodes) : Nodes := Id.run do
  let st := rsScan g
  let ix := starts g
  let mut out := #[]
  for n in ns do
    let i := ix[n.start]?.getD g.n
    let mut m := retype g st.roles i n
    if m.tags.contains "priv-fn" &&
        (g.v i != "fn" || (rsHead g i).1 != i || m.typ != "function_item") then m := untag m "priv-fn"
    if m.typ == "=unsafe" then m := untag m "unsafe"
    if m.tags.contains "doc-comments" && g.k i == "doc" && !rsDoc g st i then
      m := tagged (untag m "doc-comments") "comments"
    out := out.push m
  return overlay out st.extra

-- C --------------------------------------------------------------------------

private def cQualifier (w : String) :=
  ["const","restrict","volatile","_Atomic"].contains w

private structure CSpecs where
  past : Nat
  -- Tag name or typedef-name used as the type specifier, if any.
  name : Nat
  explicitType : Bool

-- Split declaration-specifiers from the init-declarator list. In particular
-- "unsigned int" and "struct S { ... }" are each one type, not declarators.
private def cSpecs (g : Grid) (a e : Nat) : CSpecs := Id.run do
  let mut i := g.nextCode a
  let mut seen := false
  let mut explicitTy := false
  let mut name := g.n
  for _ in [a:e] do
    if i ≥ e then break
    let w := g.v i
    let j := g.nextCode (i+1)
    if w == "_Atomic" && g.v j == "(" then
      seen := true
      explicitTy := true
      i := g.nextCode (g.after j)
    else if cQualifier w ||
        ["auto","extern","inline","register","static","typedef","_Noreturn","_Thread_local"].contains w then
      i := j
    else if ["char","short","int","long","signed","unsigned","void","double","float","_Bool","_Complex"].contains w then
      seen := true
      explicitTy := true
      i := j
    else if ["enum","struct","union"].contains w then
      seen := true
      explicitTy := true
      if j < e && g.word j then name := j
      let b := if j < e && g.word j then g.nextCode (j+1) else j
      i := if b < e && g.v b == "{" then g.nextCode (g.after b) else b
    else if !seen && g.word i && !isKey "c" w then
      name := i
      seen := true
      i := j
    else break
  return ⟨i,name,explicitTy⟩

-- The name lies inside the direct declarator, before array bounds/function
-- arguments; e.g. "(*x[2])(T arg)" binds x, not T, arg, or a bound expression.
private def cName (g : Grid) (lo hi : Nat) : Nat := Id.run do
  let mut i := g.nextCode lo
  let mut e := hi
  for _ in [lo:hi] do
    if i ≥ e then break
    let w := g.v i
    if w == "*" || cQualifier w then i := g.nextCode (i+1)
    else if w == "(" && g.mate i < e then
      e := g.mate i
      i := g.nextCode (i+1)
    else if g.word i && !isKey "c" w then return i
    else break
  return g.n

private def cNames (g : Grid) (lo hi : Nat) : Array Nat := Id.run do
  let mut a := lo
  let mut names := #[]
  for _ in [lo:hi] do
    if a ≥ hi then break
    let z := g.findVal a hi [","]
    let n := cName g a z
    if n < z then names := names.push n
    a := z+1
  return names

private def cFields (g : Grid) (r : Roles) (b e : Nat) : Roles := Id.run do
  let mut r := r
  let mut a := b+1
  for _ in [a:e] do
    if a ≥ e then break
    let z := g.findVal a e [";"]
    if z == e then break
    let ty := cSpecs g a z
    r := r.setIfInBounds ty.name "type_identifier"
    for n in cNames g ty.past z do r := r.setIfInBounds n "field_identifier"
    a := z+1
  return r

private abbrev CTypes := Std.HashMap String Unit

-- Build a declaration only with both a type and a declarator. In an ambiguous
-- "X * y" for-initializer an unseen X is not by itself evidence of a typedef.
private def cDeclaration (g : Grid) (types : CTypes) (a endAt : Nat) :
    Option (Node × Nat) := Id.run do
  let ty := cSpecs g a endAt
  if ty.past ≥ endAt || (!ty.explicitType && ty.name ≥ g.n) then return none
  if !ty.explicitType && !types.contains (g.v ty.name) && !g.word ty.past then return none
  let n := cName g ty.past endAt
  if n ≥ endAt then return none
  let h := g.findVal ty.past endAt [";","{","="]
  if h ≥ endAt || g.v h == "{" then return none -- function definition
  let e := if g.v h == "=" then g.findVal (h+1) endAt [";"] else h
  if e ≥ endAt then return none
  let t := g.cover a (prev g ty.past)
  let d := g.cover ty.past (prev g e)
  return some (node (g.cover a e) "declaration" ["declaration","variable"] (g.v n)
    [("type",t),("declarator",d)],ty.name)

private def cPPEnd (g : Grid) (lo : Nat) : Nat := Id.run do
  let mut p := lo
  for _ in [lo:g.cs.size] do
    let z := lineEnd g.cs p g.cs.size
    p := afterNL g.cs z g.cs.size
    if z ≥ g.cs.size || ch g.cs (z-1) != '\\' then break
  return p

-- The old declaration recognizer can accept a postfix/update expression
-- ending at a semicolon. These operators cannot introduce a C declarator.
private def cUpdate (g : Grid) (i : Nat) :=
  g.word i && !isKey "c" (g.v i) &&
    ["++","--","=","+=","-=","*=","/=",".","->"].contains (g.v (g.nextCode (i+1)))

private def cLang (g : Grid) (ns : Nodes) : Nodes := Id.run do
  let ix := starts g
  let mut r : Roles := Array.replicate g.n ""
  let mut types : CTypes := {}
  let mut bodies := Array.replicate g.n false
  let mut extra := #[]
  let mut ppEnd := 0
  for i in [0:g.n] do
    if (g.t i).start < ppEnd || g.note i then continue
    let w := g.v i
    let j := g.nextCode (i+1)
    if w == "#" && g.firstOnLine i then
      ppEnd := cPPEnd g (g.t i).start
      if (g.t j).start < ppEnd && g.word j then r := r.setIfInBounds j ("=" ++ g.v j)
      continue
    if w == "typedef" then
      let z := g.findVal j (lim g i) [";"]
      let ty := cSpecs g i z
      r := r.setIfInBounds ty.name "type_identifier"
      for n in cNames g ty.past z do
        types := types.insert (g.v n) ()
        r := r.setIfInBounds n "type_identifier"
      continue
    if ["struct","union","enum"].contains w then
      if g.word j then r := r.setIfInBounds j "type_identifier"
      let b := if g.word j then g.nextCode (j+1) else j
      if g.v b == "{" && g.mate b < g.n then
        bodies := bodies.setIfInBounds b true
        if w != "enum" then r := cFields g r b (g.mate b)
    if !g.word i then continue
    let p := g.par i
    let before := prev g i
    let stmtStart := (p ≥ g.n || (g.v p == "{" && !(bodies[p]?.getD false))) &&
      (before ≥ g.n || (g.t before).start < ppEnd || ["{","}",";"].contains (g.v before))
    let forInit := g.v p == "(" && before == p && g.v (prev g p) == "for"
    if stmtStart || forInit then
      if let some (d,t) := cDeclaration g types i (lim g i) then
        r := r.setIfInBounds t "type_identifier"
        extra := extra.push d
  -- Existing parameter and function declarations also provide unambiguous
  -- type positions, without classifying all uses of the spelling as types.
  for n in ns do
    if ["declaration","parameter_declaration","function_definition","field_declaration"].contains n.typ then
      if let some (_,t) := n.fields.find? (fun kv => kv.1 == "type") then
        let i := ix[t.start]?.getD g.n
        if i < g.n && !cUpdate g i then
          r := r.setIfInBounds (cSpecs g i (lim g i)).name "type_identifier"
  let mut out := #[]
  for n in ns do
    let i := ix[n.start]?.getD g.n
    let m := retype g r i n
    if m.typ == "declaration" && cUpdate g i then
      out := out.push (node m.toSpan "expression_statement"
        (m.tags.filter fun t => t != "variable" && t != "declaration"))
    else
      out := out.push (if m.typ == "declaration" then tagged (tagged m "declaration") "variable" else m)
  return overlay out extra

-- C# -------------------------------------------------------------------------

-- "var" is contextual: a local type in "var x = ...", but an ordinary name
-- in "int var", "obj.var", and interpolation expressions such as "{var}".
private def csImplicit (g : Grid) (i : Nat) : Bool := Id.run do
  if g.v i != "var" || [".","?.","::"].contains (g.v (prev g i)) then return false
  let j := g.nextCode (i+1)
  if g.v j == "(" && g.mate j < g.n then return g.v (g.nextCode (g.after j)) == "="
  if !g.word j then return false
  return ["=",",",";","in"].contains (g.v (g.nextCode (j+1))) || g.v (prev g i) == "out"

-- The lexer already isolated the interpolation holes (respecting doubled
-- braces and quoted text). Lex the expression at its original offsets, not
-- the literal text or the format clause following a top-level colon.
private def csHole (outerG : Grid) : Nat → Span → Nodes
  | 0, _ => #[]
  | fuel+1, h => Id.run do
    let g := grid outerG.cs (lex "csharp" outerG.cs h.start h.stop) outerG.lines
    let e := g.findVal 0 g.n [":"]
    let mut ns := #[]
    for i in [0:e] do
      if g.word i && wordType "csharp" g i == "identifier" && !csImplicit g i then
        ns := ns.push (node (g.sp i) "identifier" ["identifier"] (g.v i))
      for inner in (g.t i).holes do
        if h.start < inner.start && inner.stop ≤ h.stop then
          ns := ns ++ csHole outerG fuel inner
    return ns

-- A comma-separated attribute can have comments before its name or after its
-- arguments. Leave such trivia outside the capture, but keep trivia between
-- the name and its argument list.
private def csTrim (g : Grid) (ix : Std.HashMap Nat Nat) (s : Span) : Span := Id.run do
  let a := g.nextCode (ix[s.start]?.getD g.n)
  if a ≥ g.n || (g.t a).start ≥ s.stop then return s
  let past := g.seek a (lim g a) (fun i => (g.t i).start ≥ s.stop)
  let b := prev g past
  let sp := g.cover a b
  return if sp.start < sp.stop && containsSpan s sp then sp else s

private def csharp (g : Grid) (ns : Nodes) : Nodes := Id.run do
  let ix := starts g
  let mut r : Roles := Array.replicate g.n ""
  let mut extra := #[]
  for i in [0:g.n] do
    if csImplicit g i then r := r.setIfInBounds i "implicit_type"
    for h in (g.t i).holes do extra := extra ++ csHole g (h.stop-h.start+1) h
  let mut out := #[]
  for n in ns do
    let i := ix[n.start]?.getD g.n
    let mut m := retype g r i n
    if m.typ == "attribute" then
      let fs := m.fields.map (fun (k,sp) => (k, if k == "name" then csTrim g ix sp else sp))
      let label := (fs.find? (fun kv => kv.1 == "name")).map (fun kv => g.text kv.2)
      m := tagged {m with toSpan := csTrim g ix m.toSpan, fields := fs, label := label.getD m.label} "attribute"
    else if m.typ == "" && m.tags.contains "attribute" then
      -- This synthetic name-only capture is superseded by the full attribute.
      m := untag m "attribute"
      if m.tags.isEmpty then continue
    else if m.typ == "using_directive" then
      let u := if g.v i == "global" then g.nextCode (i+1) else i
      let a := g.nextCode (u+1)
      if g.v u == "using" && g.word a && g.v (g.nextCode (a+1)) == "=" then
        extra := extra.push (node (g.sp a) "identifier" ["usings","identifier"] (g.v a))
    out := out.push m
  return overlay out extra

def refine (l : String) (g : Grid) (ns : Nodes) : Nodes :=
  match l with
  | "rust" => rust g ns
  | "c" => cLang g ns
  | "csharp" => csharp g ns
  | _ => ns

end Srgn.CRefine
