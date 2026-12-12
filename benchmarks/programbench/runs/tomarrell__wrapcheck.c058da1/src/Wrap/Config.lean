import Wrap.Types
namespace Wrap.Config
open Wrap.Types

abbrev Chars := List Char
abbrev PredC := Char → Bool
abbrev Step := Array Char → List Nat → List Nat

def lit (ci : Bool) (c : Char) : PredC :=
  fun x => if ci then c.toLower == x.toLower else c == x

def word (c : Char) := c.isAlphanum || c == '_'

def esc (ci : Bool) (c : Char) : PredC :=
  match c with
  | 'd' => Char.isDigit
  | 'D' => fun x => !x.isDigit
  | 'w' => word
  | 'W' => fun x => !word x
  | 's' => Char.isWhitespace
  | 'S' => fun x => !x.isWhitespace
  | 'n' => lit ci '\n'
  | 'r' => lit ci '\r'
  | 't' => lit ci '\t'
  | _ => lit ci c

def eat (f : PredC) : Step := fun a ns =>
  ns.filterMap fun i => if (a[i]?).any f then some (i+1) else none

def cat (p q : Step) : Step := fun a ns => q a (p a ns)
def alt (p q : Step) : Step := fun a ns => (p a ns ++ q a ns).eraseDups
def skip : Step := fun _ ns => ns
def failStep : Step := fun _ _ => []

-- Positions, rather than backtracking paths, form the active states.
def times (p : Step) (lo : Nat) (hi : Option Nat) : Step := fun a ns => Id.run do
  let mut cur := ns
  for _ in [:lo] do
    let t := p a cur
    if cur == t || t.isEmpty then
      cur := t
      break
    cur := t
  let mut seen := cur
  for _ in [:(hi.map (· - lo)).getD (a.size+1)] do
    cur := (p a cur).filter (!seen.contains ·)
    if cur.isEmpty then break
    seen := cur ++ seen
  return seen

def cls (ci glob neg first : Bool) (acc : List PredC) : Chars → Except String (PredC × Chars)
  | [] => .error "missing closing ]"
  | ']'::xs => if first && !glob then cls ci glob neg false (lit ci ']' :: acc) xs
               else .ok (fun c => acc.any (· c) != neg, xs)
  | '\\'::c::xs => cls ci glob neg false ((if glob then lit ci c else esc ci c)::acc) xs
  | x::'-'::y::xs =>
    if y == ']' then cls ci glob neg false (lit ci x::lit ci '-'::acc) (y::xs)
    else if x > y then .error ("invalid character class range: " ++ String.ofList [x,'-',y])
    else
      let r := fun c => x ≤ c && c ≤ y
      cls ci glob neg false ((fun c => r c || (ci && (r c.toUpper || r c.toLower)))::acc) xs
  | x::xs => cls ci glob neg false (lit ci x :: acc) xs

structure Frame where
  branches : Step := failStep
  seqn : Step := skip
  last : Option Step := none
  ci : Bool := false
  quantified : Bool := false

def Frame.chain (f : Frame) := cat f.seqn (f.last.getD skip)
def Frame.push (f : Frame) (p : Step) : Frame :=
  { f with seqn := f.chain, last := some p, quantified := false }
def Frame.close (f : Frame) := alt f.branches f.chain

def quant : Chars → Option (Nat × Option Nat × Chars)
  | '*'::xs => some (0, none, xs)
  | '+'::xs => some (1, none, xs)
  | '?'::xs => some (0, some 1, xs)
  | '{'::xs => do
    let s := xs.takeWhile (· != '}')
    let '}'::ys := xs.drop s.length | none
    match (String.ofList s).splitOn "," with
    | [m] => let n ← m.toNat?; return (n, some n, ys)
    | [m,n] =>
      let l ← m.toNat?
      if n == "" then return (l, none, ys)
      return (l, some (← n.toNat?), ys)
    | _ => none
  | _ => none

def reMsg (why s : String) := "error parsing regexp: " ++ why ++ ": " ++ "\x60" ++ s ++ "\x60"

def compile (s : String) (glob := false) : Except String (String → Bool) := do
  let mut f : Frame := {}
  let mut stack : List Frame := []
  let mut xs := s.toList
  let mut prev := ""
  for _ in [:s.length] do
    let c::tail := xs | break
    let orig := xs
    xs := tail
    if c == '\\' then
      if glob && tail.isEmpty then continue
      let d::rest := tail | throw (if glob then "unexpected end of input" else reMsg "trailing backslash" "\\")
      xs := rest
      if glob then f := f.push (eat (lit false d))
      else if d == 'A' then f := f.push (fun _ => List.filter (· == 0))
      else if d == 'z' then f := f.push (fun a => List.filter (· == a.size))
      else if d == 'b' || d == 'B' then
        f := f.push fun a => List.filter fun i =>
          (((i > 0 && a[i-1]?.any word) != a[i]?.any word) == (d == 'b'))
      else if d.isAlphanum && !"dDwWsSnrtfav".toList.contains d then
        throw (reMsg "invalid escape sequence" (String.ofList ['\\',d]))
      else f := f.push (eat (esc f.ci d))
    else if c == '[' then
      let neg := tail.head? == some (if glob then '!' else '^')
      let body := tail.drop (if neg then 1 else 0)
      if glob then
        if body.head? == some ']' then throw "could not parse range"
        if let lo :: '-' :: hi :: rest := body then
          if rest.isEmpty || hi == ']' then throw "unexpected end of input"
          if rest.head? != some ']' then throw "expected close range character"
          if hi < lo then throw ("hi character '" ++ String.singleton hi ++ "' should be greater than lo '" ++ String.singleton lo ++ "'")
      match cls f.ci glob neg true [] body with
      | .ok (p, ys) =>
        xs := ys
        f := f.push (eat p)
      | .error why =>
        if glob then throw "unexpected end of input"
        if why == "missing closing ]" then throw (reMsg why (String.ofList orig))
        throw ("error parsing regexp: " ++ why.replace ": " ": \x60" ++ "\x60")
    else if c == (if glob then '{' else '(') then
      let mut ci := f.ci
      if !glob && tail.head? == some '?' then
        let flags := (tail.drop 1).takeWhile ("imsU-".toList.contains ·)
        let mut on := true
        for k in flags do
          if k == '-' then on := false
          if k == 'i' then ci := on
        let sep::rest := tail.drop (flags.length+1) |
          throw (reMsg "invalid or unsupported Perl syntax" (String.ofList orig))
        xs := rest
        if sep == ')' && !flags.isEmpty then
          f := { f with ci }
          continue
        if sep != ':' then throw (reMsg "invalid or unsupported Perl syntax" (String.ofList (orig.take (flags.length+3))))
      stack := f :: stack
      f := { ci }
    else if c == (if glob then '}' else ')') && (!glob || !stack.isEmpty) then
      let outer::rest := stack | throw (reMsg "unexpected )" s)
      stack := rest
      f := outer.push f.close
    else if c == (if glob then ',' else '|') && (!glob || !stack.isEmpty) then
      f := { ci := f.ci, branches := f.close }
    else if glob then
      let p := eat (fun _ => true)
      f := f.push (if c == '*' then times p 0 none else if c == '?' then p else eat (lit false c))
    else if c == '^' then f := f.push (fun _ => List.filter (· == 0))
    else if c == '$' then f := f.push (fun a => List.filter (· == a.size))
    else if c == '.' then f := f.push (eat (· != '\n'))
    else if let some (lo,hi,rest) := quant orig then
      let op := String.ofList (orig.take (orig.length - rest.length))
      if lo > 1000 || hi.any (fun h => h < lo || h > 1000) then throw (reMsg "invalid repeat count" op)
      let some p := f.last | throw (reMsg "missing argument to repetition operator" op)
      if f.quantified then throw (reMsg "invalid nested repetition operator" (prev ++ op))
      xs := if rest.head? == some '?' then rest.drop 1 else rest
      prev := op
      f := { f with last := some (times p lo hi), quantified := true }
    else f := f.push (eat (lit f.ci c))
  if !stack.isEmpty then
    if !glob then throw (reMsg "missing closing )" s)
    for outer in stack do f := outer.push f.close
  let p := f.close
  return fun str =>
    let a := str.toList.toArray
    if glob then (p a [0]).contains a.size else !(p a (List.range (a.size+1))).isEmpty

def defaults := [".Errorf(", "errors.New(", "errors.Unwrap(", "errors.Join(", ".Wrap(",
  ".Wrapf(", ".WithMessage(", ".WithMessagef(", ".WithStack("]
def keys := ["ignoreSigs","extraIgnoreSigs","ignoreSigRegexps","ignorePackageGlobs","ignoreInterfaceRegexps"]

def trim (s : String) := s.trimAscii.toString

def yamlErr (line : Nat) (why : String) :=
  "yaml: " ++ (if line == 0 then "" else "line " ++ toString line ++ ": ") ++ why

-- Split only between YAML tokens. Brackets inside plain block scalars
-- (notably regular expressions) are ordinary characters.
def splitY (s : String) (sep : Char) : List String × Bool := Id.run do
  let mut parts := []
  let mut cur := ""
  let mut quote := '\x00'
  let mut sl := false
  let mut depth := 0
  let mut start := true
  let mut space := true
  let mut cs := s.toList
  for c in s.toList do
    cs := cs.drop 1
    if quote != '\x00' then
      if sl then sl := false
      else if quote == '"' && c == '\\' then sl := true
      else if c == quote then
        quote := '\x00'
        start := true
    else if c == '#' && space then break
    else if start && (c == '"' || c == '\'') then quote := c
    else if start && (c == '[' || c == '{') then depth := depth + 1
    else if depth > 0 && (c == ']' || c == '}') then depth := depth - 1
    else if c == ',' && (depth > 0 || sep == ',') ||
        c == ':' && (cs.isEmpty || cs.head?.any Char.isWhitespace || cs.head? == some '[' || cs.head? == some '"' || cs.head? == some 't' || cs.head? == some 'f') then
      if c == sep && depth == 0 then
        parts := trim cur :: parts
        cur := ""
        start := true
        space := true
        continue
      start := true
    else if !c.isWhitespace then start := start && c == '-' && cs.head?.any Char.isWhitespace
    space := c.isWhitespace
    cur := cur.push c
  return ((trim cur :: parts).reverse, depth != 0 || quote != '\x00')

def inner (s : String) := String.ofList ((s.toList.drop 1).dropLast)

def scalar (n : Nat) (s : String) : Except String String := do
  if s.startsWith "'" then return (inner s).replace "''" "'"
  if s.startsWith "\"" then
    let mut out := ""
    let mut escape := false
    for c in (inner s).toList do
      if escape then
        if !"\\\"/ nrtbf0av".toList.contains c then throw (yamlErr (if n == 1 then 0 else n) "found unknown escape character")
        out := out.push (match c with
          | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | _ => c)
        escape := false
      else if c == '\\' then escape := true
      else out := out.push c
    return out
  if s.startsWith "*" then
    throw ("yaml: unknown anchor '" ++ (s.drop 1).toString ++ "' referenced")
  return s

def nullY (s : String) := s.isEmpty || s == "~" || s.toLower == "null"
def dash (s : String) := s == "-" || s.startsWith "- "

def badType (n : Nat) (s ty : String) :=
  let desc :=
    if s.startsWith "[" || dash s then "!!seq"
    else if s.startsWith "{" || s.contains ": " then "!!map"
    else
      let q := s.startsWith "'" || s.startsWith "\""
      let tag := if q then "str" else if s.toInt?.isSome then "int" else if ["true","false"].contains s.toLower then "bool" else "str"
      let s := if q then inner s else s
      let v := if s.length > 10 then (s.take 7).toString ++ "..." else s
      "!!" ++ tag ++ " \x60" ++ v ++ "\x60"
  "yaml: unmarshal errors:\n  line " ++ toString n ++ ": cannot unmarshal " ++ desc ++ " into " ++ ty

structure Raw where
  lists : List (String × List String) := []
  internal : Bool := false

def Raw.add (r : Raw) (key : String) (n : Nat) (vals : List String) : Except String Raw := do
  let mut vs := []
  for v in vals do
    if nullY v then continue
    if v.startsWith "[" || v.startsWith "{" || (splitY v ':').1.length > 1 then
      throw (badType n v "string")
    vs := (← scalar n v) :: vs
  return { r with lists := (key, (r.lists.lookup key).getD [] ++ vs.reverse) :: r.lists }

def rows (content : String) : Except String (List (Nat × Nat × String)) := do
  let mut rs := []
  let mut carry := ""
  let mut beg := 0
  let mut indent := 0
  let mut n := 0
  for line in content.splitOn "\n" do
    n := n + 1
    let s := trim line
    if s.isEmpty || s.startsWith "#" then continue
    if s == "..." || (s == "---" && !rs.isEmpty) then break
    if s == "---" || s == "{}" then continue
    if carry == "" then
      indent := (line.toList.takeWhile (· == ' ')).length
      beg := n
    let (ps, more) := splitY (carry ++ s) '\x00'
    let row := ps.headD ""
    if more then
      carry := row ++ " "
      continue
    carry := ""
    if row.startsWith "{" && row.endsWith "}" && indent == 0 then
      for entry in (splitY (inner row) ',').1 do
        if !entry.isEmpty then rs := (beg,indent,entry) :: rs
    else rs := (beg,indent,row) :: rs
  if !carry.isEmpty then
    throw (yamlErr (max 1 (n-1)) (if (trim carry).endsWith "[" || (trim carry).endsWith "," then
      "did not find expected node content" else "did not find expected ',' or ']'"))
  return rs.reverse

def decode (content : String) : Except String Raw := do
  let mut r : Raw := {}
  let mut active := ""
  let mut seen : List (String × Nat) := []
  let mut base := 0
  for (n,ind,row) in ← rows content do
    if seen.isEmpty then base := ind
    if !active.isEmpty && (dash row || ind > base) then
      if keys.contains active then
        if !dash row then throw (badType n row "[]string")
        r ← r.add active n [trim (row.drop 1).toString]
      else if active == "reportInternalErrors" then throw (badType n row "bool")
      continue
    active := ""
    let [k,v] := (splitY row ':').1 |
      if seen.isEmpty && nullY row then return r
      else if seen.isEmpty && (splitY row ':').1.length == 1 then throw (badType n row "map[string]interface {}")
      else throw (yamlErr n "mapping values are not allowed in this context")
    let k ← scalar n k
    let key := (("reportInternalErrors" :: keys).find? (·.toLower == k.toLower)).getD k
    if let some prev := seen.lookup key then
      throw ("yaml: unmarshal errors:\n  line " ++ toString n ++ ": mapping key \"" ++ key ++
        "\" already defined at line " ++ toString prev)
    seen := (key,n)::seen
    if v.isEmpty then
      active := key
      continue
    if nullY v then continue
    if keys.contains key then
      if !(v.startsWith "[" && v.endsWith "]") then
        let x ← scalar n v
        let vs := if x == "" then [] else x.splitOn ","
        r := { r with lists := (key,vs) :: r.lists }
        continue
      let vs := (splitY (inner v) ',').1
      if vs.dropLast.contains "" then throw (yamlErr (n-1) "did not find expected node content")
      r ← r.add key n vs
    else if key == "reportInternalErrors" then
      let x ← scalar n v
      let b := x.toLower
      if b == "true" || b == "t" || b == "1" then r := { r with internal := true }
      else if !["false","f","0",""].contains b then
        let failure := "failed to unmarshal config: 1 error(s) decoding:\n\n* "
        if b.startsWith "[" && b.endsWith "]" then
          throw (failure ++ "'reportInternalErrors' expected type 'bool', got unconvertible type '[]interface {}', value: '[" ++
            String.intercalate " " ((inner x).splitOn "," |>.map trim) ++ "]'")
        throw (failure ++ "cannot parse 'reportInternalErrors' as bool: strconv.ParseBool: parsing \"" ++ x ++ "\": invalid syntax")
  return r

def manyPatterns (ss : List String) (glob := false) : Except String (String → Bool) := do
  let mut pats := []
  for s in ss do
    match compile s glob with
    | .error e =>
      let msg := if glob then "unable to compile globs %!s(<nil>): " else "unable to compile regexp " ++ s ++ ": "
      throw (msg ++ e ++ "\n")
    | .ok p => pats := p::pats
  return fun x => pats.any (· x)

def analyze (r : Raw) : Except String Settings := do
  let get := fun key => (r.lists.lookup key).getD []
  let sigs := (r.lists.lookup "ignoreSigs").getD defaults ++ get "extraIgnoreSigs"
  let sigRE ← manyPatterns (get "ignoreSigRegexps")
  let pkgGlob ← manyPatterns (get "ignorePackageGlobs") true
  let ifaceRE ← manyPatterns (get "ignoreInterfaceRegexps")
  return {
    reportInternalErrors := r.internal
    ignoreSig := fun sig => sigs.any (sig.contains ·) || sigRE sig
    ignore := fun sig pkg iface =>
      sigs.any (sig.contains ·) || sigRE sig || pkgGlob pkg || (!iface.isEmpty && ifaceRE iface)
  }

def parse (content : String) : Except String Settings := do
  let raw ← decode (if content.startsWith "\uFEFF" then (content.drop 1).toString else content)
  match analyze raw with
  | .ok settings => return settings
  | .error e => return { error := e, reportInternalErrors := raw.internal }

end Wrap.Config
