import Htmlq.Types
namespace Htmlq.Url

open Htmlq.Types

/-- A parsed URL. Components retain encoded octets; absent and empty query/fragment differ. -/
structure Base where
  scheme : String
  authority : Option String := none
  path : String := ""
  query : Option String := none
  fragment : Option String := none
  opaquePath : Bool := false
  deriving Inhabited, Repr

private def suffix (marker : String) : Option String → String
  | none => ""
  | some s => marker ++ s

def Base.render (u : Base) : String :=
  let guardPath := u.authority.isNone && !u.opaquePath && u.path.startsWith "//"
  u.scheme ++ ":" ++ suffix "//" u.authority ++ (if guardPath then "/." else "") ++
    u.path ++ suffix "?" u.query ++ suffix "#" u.fragment

/-- Diagnostics have no final newline. A missing value without an error means no base/record. -/
structure Result (α : Type) where
  value : Option α := none
  warnings : List String := []
  error : Option String := none
  deriving Inhabited, Repr

private def clean (s : String) : String :=
  let dropSpace := fun (cs : List Char) => cs.dropWhile fun c => c.toNat <= 32
  let cs := (dropSpace (dropSpace s.toList).reverse).reverse
  String.ofList (cs.filter fun c => !(c == '\t' || c == '\r' || c == '\n'))

private def split1 (s : String) (delim : Char) : String × Option String :=
  let cs := s.toList
  let keep := fun c => c != delim
  (String.ofList (cs.takeWhile keep), match cs.dropWhile keep with
   | [] => none
   | _::tail => some (String.ofList tail))

private def scheme? (s : String) : Option (String × String) := do
  let (sc, rest?) := split1 s ':'
  let rest ← rest?
  let c::cs := sc.toList | none
  if c.isAlpha && cs.all (fun ch => ch.isAlphanum || ch == '+' || ch == '-' || ch == '.') then
    some (lower sc, rest)
  else none

private def defaultPort : String → Option Nat
  | "http" | "ws" => some 80
  | "https" | "wss" => some 443
  | "ftp" => some 21
  | _ => none

private def special (scheme : String) : Bool :=
  (defaultPort scheme).isSome || scheme == "file"

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat+n) else Char.ofNat ('A'.toNat+n-10)

private def encode (reserved : String) (s : String) : String :=
  String.ofList (s.toList.flatMap fun c =>
    if c.toNat < 32 || c.toNat >= 127 || reserved.contains c then
      (String.singleton c).toUTF8.data.toList.flatMap fun b =>
        ['%', hexChar (b.toNat / 16), hexChar (b.toNat % 16)]
    else [c])

private def encPath := encode " \"#<>?^`{}"
private def encFrag := encode " \"<>`"
private def encQuery (sc : String) := encode (if special sc then " \"#<>'" else " \"#<>")
private def encUser := encode " \"#<>?`{}/:;=@[\\]^|"

private def parts (sc s : String) : String × Option String × Option String :=
  let (pre, f) := split1 s '#'
  let (p, q) := split1 pre '?'
  (if special sc then p.map (fun c => if c == '\\' then '/' else c) else p,
   q.map (encQuery sc), f.map encFrag)

private def drive (seg : String) : Bool :=
  match seg.toList with
  | [letter, mark] => letter.isAlpha && (mark == ':' || mark == '|')
  | _ => false

private def normSegs (file : Bool) : List String → List String → List String
  | [], acc => acc.reverse
  | seg :: tail, acc =>
    let dots := (lower seg).replace "%2e" "."
    if dots == "." || dots == ".." then
      let keepDrive := file && (match acc with | [s] => drive s | _ => false)
      let a := if dots == ".." && !keepDrive then acc.drop 1 else acc
      if tail.isEmpty then (""::a).reverse else normSegs file tail a
    else
      let seg := if file && acc.isEmpty && drive seg then seg.replace "|" ":" else seg
      normSegs file tail (encPath seg :: acc)

private def absolutePath (sc raw : String) : String :=
  let tail := if raw.startsWith "/" then String.ofList (raw.toList.drop 1) else raw
  "/" ++ String.intercalate "/" (normSegs (sc == "file") (tail.splitOn "/") [])

private def digit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat) else
    let d := c.toLower
    if 'a' <= d && d <= 'f' then some (d.toNat - 'a'.toNat + 10) else none

-- The largest accepted numerical component is a full IPv4 address. Saturate one beyond it.
private def digits? (radix : Nat) (cs : List Char) : Option Nat :=
  cs.foldlM (fun n c => do
    let d ← digit? c
    guard (d < radix)
    return min 4294967296 (n * radix + d)) 0

private def ipNumber (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | '0' :: 'x' :: ds | '0' :: 'X' :: ds => digits? 16 ds
  | '0' :: ds => digits? 8 ds
  | ds => digits? 10 ds

private def domainOrIPv4 (domain : String) : Option String := do
  let labels := domain.splitOn "."
  let labels := if domain.endsWith "." then labels.dropLast else labels
  let last := labels.getLast?.getD ""
  if !(ipNumber last).isSome && (last.isEmpty || !last.toList.all Char.isDigit) then
    return domain
  guard (labels.length <= 4)
  let ns ← labels.mapM ipNumber
  let n ← ns.getLast?
  let heads := ns.dropLast
  guard (heads.all (· < 256) && n < 256 ^ (4 - heads.length))
  let value := heads.foldl (fun v byte => 256 * v + byte) 0 * 256 ^ (4 - heads.length) + n
  return String.intercalate "." ([3, 2, 1, 0].map (fun i => toString (value / 256 ^ i % 256)))

private def ipv4Tail (s : String) : Option (List Nat) := do
  let [a,b,c,d] := s.splitOn "." | none
  let [w,x,y,z] ← [a,b,c,d].mapM (fun p => do
    guard (!p.isEmpty && p.length <= 3 && (p == "0" || !p.startsWith "0"))
    let n ← digits? 10 p.toList
    guard (n < 256)
    return n) | none
  return [w * 256 + x, y * 256 + z]

private def ipv6Side (s : String) (allowV4 : Bool) : Option (List Nat) := do
  if s.isEmpty then return []
  let xs := s.splitOn ":"
  guard (xs.length <= 8)
  let endPiece := xs.getLast?.getD ""
  let v4 := allowV4 && endPiece.contains '.'
  let hs ← (if v4 then xs.dropLast else xs).mapM fun p => do
    guard (!p.isEmpty && p.length <= 4)
    digits? 16 p.toList
  if v4 then return hs ++ (← ipv4Tail endPiece)
  return hs

private def hexWord (n : Nat) : String :=
  let ds := [n / 4096, n / 256 % 16, n / 16 % 16, n % 16].dropWhile (· == 0)
  if ds.isEmpty then "0" else String.ofList (ds.map fun d => (hexChar d).toLower)

private def ipv6 (s : String) : Option String := do
  let ns ← match s.splitOn "::" with
    | [single] => ipv6Side single true
    | [l,r] => do
      let left ← ipv6Side l false
      let right ← ipv6Side r true
      guard (left.length + right.length < 8)
      pure (left ++ List.replicate (8 - left.length - right.length) 0 ++ right)
    | _ => none
  guard (ns.length == 8)
  let (i, len) := (List.range 8).foldl (fun (best : Nat × Nat) k =>
    let n := ((ns.drop k).takeWhile (· == 0)).length
    if n > best.2 then (k,n) else best) (0,1)
  let hexes := fun xs => String.intercalate ":" ((xs : List Nat).map hexWord)
  let middle := if len < 2 then hexes ns else hexes (ns.take i) ++ "::" ++ hexes (ns.drop (i+len))
  return "[" ++ middle ++ "]"

private def unpct : List Char → Option (List UInt8)
  | [] => some []
  | '%' :: a :: b :: cs => do
    let x ← digit? a
    let y ← digit? b
    return UInt8.ofNat (x*16+y) :: (← unpct cs)
  | '%' :: _ => none
  | c :: cs => do return (String.singleton c).toUTF8.data.toList ++ (← unpct cs)

private def hostForbidden (c : Char) : Bool :=
  c.toNat == 0 || " \t\n\r#/:<>?@[\\]^|".contains c

-- RFC 3492's variable-length integer and bias adaptation for non-ASCII DNS labels.
private def aceDigit (n : Nat) : Char :=
  if n < 26 then Char.ofNat ('a'.toNat + n) else Char.ofNat ('0'.toNat + n - 26)

private def aceDelta (bias : Nat) : Nat → Nat → Nat → List Char
  | 0, q, _ => [aceDigit q]
  | fuel+1, q, k =>
    let t := min 26 (max 1 (k-bias))
    if q < t then [aceDigit q]
    else aceDigit (t + (q-t) % (36-t)) :: aceDelta bias fuel ((q-t)/(36-t)) (k+36)

private def aceBias : Nat → Nat → Nat → Nat
  | 0, d, k => k + 36*d/(d+38)
  | fuel+1, d, k =>
    if d > 455 then aceBias fuel (d/35) (k+36) else k + 36*d/(d+38)

private def aceLabel (label : String) : String := Id.run do
  let cs := label.toList
  let basic := cs.filter (fun c => c.toNat < 128)
  if basic.length == cs.length then return label
  let mut out := "xn--" ++ String.ofList basic ++ (if basic.isEmpty then "" else "-")
  let mut h := basic.length
  let mut n := 128
  let mut delta := 0
  let mut bias := 72
  let nums := cs.map Char.toNat
  for m in ((nums.filter (· >= 128)).mergeSort).eraseDups do
    delta := delta + (m - n) * (h+1)
    for x in nums do
      if x < m then delta := delta + 1
      if x == m then
        out := out ++ String.ofList (aceDelta bias (delta+1) delta 36)
        let scaled := delta / (if h == basic.length then 700 else 2)
        let d := scaled + scaled/(h+1)
        bias := aceBias (d+1) d 0
        delta := 0
        h := h+1
    delta := delta+1
    n := m+1
  return out

-- Fold common compatibility forms before splitting into labels. No external DNS/IDNA service.
private def domainChar (c : Char) : Char :=
  let n := c.toNat
  if n == 0x3002 || n == 0xff61 then '.'
  else if 0xff01 <= n && n <= 0xff5e then (Char.ofNat (n - 0xfee0)).toLower
  else if (0xc0 <= n && n <= 0xd6) || (0xd8 <= n && n <= 0xde) then Char.ofNat (n+32)
  else c.toLower

private def domain? (raw : String) : Option String := do
  let s ← if raw.contains '%' then do
    let bs ← unpct raw.toList
    String.fromUTF8? ⟨bs.toArray⟩
    else some raw
  let s := s.map domainChar
  guard (!s.toList.any (fun c => hostForbidden c || c == '%' || c.toNat < 32 ||
    (127 <= c.toNat && c.toNat <= 159) || c.toNat == 0xfffd))
  domainOrIPv4 (String.intercalate "." ((s.splitOn ".").map aceLabel))

private def parsePort (sc p : String) : Except String String := do
  if p.isEmpty then return ""
  if p.toList.all Char.isDigit then
    if let some n := digits? 10 p.toList then
      if n <= 65535 then
        return if defaultPort sc == some n then "" else ":" ++ toString n
  throw "invalid port number"

private def splitHostPort (hp : String) : Except String (String × Option String) := do
  if hp.startsWith "[" then
    let (h, after?) := split1 hp ']'
    let some after := after? | throw "invalid IPv6 address"
    if after.isEmpty then return (h ++ "]", none)
    if !after.startsWith ":" then throw "invalid IPv6 address"
    return (h ++ "]", some (String.ofList (after.toList.drop 1)))
  return split1 hp ':'

private def authority (sc raw : String) : Except String String := do
  let atParts := (raw.splitOn "@").reverse
  let hp := atParts.head?.getD ""
  let credentials := (atParts.drop 1).reverse
  let (h, p) ← splitHostPort hp
  if sc == "file" && (!credentials.isEmpty || p.isSome) then
    throw "invalid file authority"
  if h.isEmpty && ((special sc && sc != "file") || !credentials.isEmpty || p.isSome) then
    throw "empty host"
  let host ← if h.startsWith "[" then
      match ipv6 (String.ofList (h.toList.drop 1).dropLast) with
      | some value => pure value
      | none => throw "invalid IPv6 address"
    else if special sc && !h.isEmpty then
      match domain? h with
      | some value => pure value
      | none => throw "invalid domain"
    else if h.toList.any hostForbidden then
      throw "invalid host character"
    else pure (encode "" h)
  let port ← parsePort sc (p.getD "")
  let (user, pass) := split1 (String.intercalate "@" credentials) ':'
  let pw := pass.getD ""
  let creds := if user.isEmpty && pw.isEmpty then "" else
    encUser user ++ (if pw.isEmpty then "" else ":" ++ encUser pw) ++ "@"
  return creds ++ (if sc == "file" && host == "localhost" then "" else host) ++ port

private def afterAuthority (sc afterSlashes : String) (q f : Option String) : Except String Base := do
  let (hp, rawPath) := split1 afterSlashes '/'
  if sc == "file" && drive hp then
    return {scheme := sc, authority := some "", path := absolutePath sc afterSlashes, query := q, fragment := f}
  let auth ← authority sc hp
  let path := if !special sc && rawPath.isNone then ""
              else absolutePath sc ("/" ++ rawPath.getD "")
  return {scheme := sc, authority := some auth, path := path, query := q, fragment := f}

private def absolute (sc rest : String) : Except String Base := do
  let (p, q, f) := parts sc rest
  if sc == "file" then
    if p.startsWith "//" then
      return ← afterAuthority sc (String.ofList (p.toList.drop 2)) q f
    return {scheme := sc, authority := some "", path := absolutePath sc p, query := q, fragment := f}
  if special sc then
    return ← afterAuthority sc (String.ofList (p.toList.dropWhile (· == '/'))) q f
  if p.startsWith "//" then
    return ← afterAuthority sc (String.ofList (p.toList.drop 2)) q f
  if p.startsWith "/" then
    return {scheme := sc, path := absolutePath sc p, query := q, fragment := f}
  return {scheme := sc, path := encode "" p, query := q, fragment := f, opaquePath := true}

/-- Parse a standalone base URL, without inventing a scheme for relative strings. -/
def parse (s : String) : Except String Base :=
  match scheme? (clean s) with
  | some (sc, rest) => absolute sc rest
  | none => .error "relative URL without a base"

private def relative (b : Base) (s : String) : Except String Base := do
  let (p, q, f) := parts b.scheme s
  if b.opaquePath then
    if !s.startsWith "#" then throw "relative URL with a cannot-be-a-base base"
    return {b with fragment := f}
  if p.startsWith "//" then
    let cs := if special b.scheme && b.scheme != "file" then p.toList.dropWhile (· == '/')
              else p.toList.drop 2
    return ← afterAuthority b.scheme (String.ofList cs) q f
  if p.isEmpty then
    return {b with query := q.orElse fun _ => b.query, fragment := f}
  let segs := b.path.splitOn "/"
  let baseDrive := segs[1]?.getD ""
  let file := b.scheme == "file"
  let merged := if p.startsWith "/" then
      let absoluteSegs := p.splitOn "/"
      if file && drive baseDrive && !drive (absoluteSegs[1]?.getD "") then
        "/" ++ baseDrive ++ p else p
    else if file && drive ((p.splitOn "/").head?.getD "") then p
    else
      let dir := if file && drive baseDrive && segs.length == 2 then segs else segs.dropLast
      String.intercalate "/" (dir ++ [p])
  return {b with path := absolutePath b.scheme merged, query := q, fragment := f}

/-- Resolve and serialize one reference. No host IO; callers decide what to do on failure. -/
def resolve (b : Base) (s : String) : Except String String := do
  let raw := clean s
  let u ← match scheme? raw with
    | none => relative b raw
    | some (sc, rest) =>
      if sc == b.scheme && special sc then relative b rest else absolute sc rest
  return u.render

/-- Only the first base element in document order participates, even if it lacks href. -/
def firstBaseHref (d : Doc) : Option String := do
  let i ← (elementIds d).find? (fun i => (node d i).tag == "base")
  attr? (node d i) "href"

/-- In detection mode try the document base first. Both parses are standalone and silent. -/
def effectiveBase? (d : Doc) (detectBase : Bool) (explicit : Option String) : Option Base :=
  let asBase := fun s => (parse s).toOption
  let detected := if detectBase then (firstBaseHref d).bind asBase else none
  detected.orElse fun _ => explicit.bind asBase

def eligible (n : Node) (key : String) : Bool :=
  n.kind == .element && key == "href" &&
    (n.tag == "a" || n.tag == "link" || n.tag == "area")

/-- Extract one record, without modifying the DOM. A failed join yields the unchanged base. -/
def attribute? (base : Option Base) (n : Node) (key : String) : Option String := do
  if n.ns != "html" && (adjustedLocal? key).isSome then none else pure ()
  let raw ← attr? n key
  if let some b := base then
    if eligible n key then
      match resolve b raw with
      | .ok value => return value
      | .error _ => return b.render
  return raw

/-- Record-oriented API retained for callers; both diagnostics fields remain empty. -/
def effectiveBase (d : Doc) (explicit : Option String) (detect : Bool) : Result Base :=
  {value := effectiveBase? d detect explicit}

def attributeRecord (base : Option Base) (n : Node) (key : String) : Result String :=
  {value := attribute? base n key}

end Htmlq.Url


