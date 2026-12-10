import Spin.Types
namespace Spin.Net

open Spin.Types

private abbrev Ink := String → Piece

private structure UrlInk where
  http : Ink
  https : Ink
  host : Ink
  path : Ink
  mark : Ink
  key : Ink
  value : Ink

private def urlInk (o : Options) : UrlInk :=
  { http := o.paint "urls.http" "2;31", https := o.paint "urls.https" "2;32"
    host := o.paint "urls.host" "2;34", path := o.paint "urls.path" "34"
    mark := o.paint "urls.symbols" "31", key := o.paint "urls.query_params_key" "35"
    value := o.paint "urls.query_params_value" "36" }

private def hostChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '.' || c == '_'

private def urlDataChar (c : Char) : Bool :=
  hostChar c || c == '%' || c == '+' || c == '~'

-- The outer URL accepts more punctuation in the query than an individual
-- key/value. For example, "?bad:part&=x" has one pair, with an empty key.
private def queryChar (c : Char) : Bool :=
  urlDataChar c || ":;!&'()*,/=?@".toList.contains c

private def addPlain (s : Chars) (i j : Nat) (acc : Run) : Run :=
  if i < j then .plain (sub s i j) :: acc else acc

private def queryTail (p : UrlInk) (s : Chars) (stop : Nat) : Nat → Nat → Nat → Run → Run
  | 0, _, start, acc => (addPlain s start stop acc).reverse
  | fuel+1, j, start, acc =>
    if j >= stop then (addPlain s start stop acc).reverse
    else if atC s j == '?' || atC s j == '&' then
      let k := span urlDataChar s (j+1)
      if atC s k == '=' then
        let e := span urlDataChar s (k+1)
        let acc := p.value (sub s (k+1) e) :: p.mark "=" ::
          p.key (sub s (j+1) k) :: p.mark (sub s j (j+1)) :: addPlain s start j acc
        queryTail p s stop fuel e e acc
      else queryTail p s stop fuel k start acc
    else queryTail p s stop fuel (j+1) start acc

private def urlM (p : UrlInk) (s : Chars) (i : Nat) : Option (Nat × Run) := do
  guard (atC s i == 'h')
  let (h, scheme) ←
    if sub s i (i+8) == "https://" then some (i+8, p.https "https")
    else if sub s i (i+7) == "http://" then some (i+7, p.http "http")
    else none
  let j := span hostChar s h
  guard (j > h)
  let k := if atC s j == '/' then span (fun c => urlDataChar c || c == '/') s j else j
  let rev := [p.path (sub s j k), p.host (sub s h j), Piece.plain "://", scheme]
  if atC s k == '?' then
    let stop := span queryChar s k
    return (stop, queryTail p s stop (stop-k) k k rev)
  return (k, rev.reverse)

-- A raw suffix of a query and the raw text after it are still one plain
-- region for later passes (e.g. "http://x?proc[42]").
private def joinPlain (r : Run) : Run :=
  r.foldr (fun p acc => match p, acc with
    | .plain a, .plain b :: tail => .plain (a ++ b) :: tail
    | _, _ => p :: acc) []

def urls (o : Options) (r : Run) : Run :=
  plainMap (fun line => joinPlain (scan (urlM (urlInk o)) line)) r

private structure PathInk where
  sep : Ink
  segment : Ink

private def pathInk (o : Options) : PathInk :=
  { sep := o.paint "paths.separator" "33", segment := o.paint "paths.segment" "32" }

private def pathChar (c : Char) : Bool := hostChar c

private def pathTail (s : Chars) : Nat → Nat → Nat
  | 0, j => j
  | fuel+1, j =>
    if atC s j == '/' && pathChar (atC s (j+1)) then
      pathTail s fuel (span pathChar s (j+1))
    else j

private def paintPath (p : PathInk) (s : Chars) (stop : Nat) : Nat → Nat → Run → Run
  | 0, _, acc => acc.reverse
  | fuel+1, i, acc =>
    if i >= stop then acc.reverse
    else if atC s i == '/' then paintPath p s stop fuel (i+1) (p.sep "/" :: acc)
    else
      let j := if atC s i == '~' then i+1 else span pathChar s i
      paintPath p s stop fuel j (p.segment (sub s i j) :: acc)

-- The optional leading component is a name, "~", or a slash. After
-- that, at least two slash/nonempty-segment pairs are required.
private def pathM (p : PathInk) (s : Chars) (i : Nat) : Option (Nat × Run) := do
  let t ← if atC s i == '/' then
      some (if atC s (i+1) == '/' then i+2 else i+1)
    else do
      let a ← if atC s i == '~' then some (i+1) else do
        guard (pathChar (atC s i) && (i == 0 || !pathChar (atC s (i-1))))
        pure (span pathChar s i)
      guard (atC s a == '/')
      pure (a+1)
  guard (pathChar (atC s t))
  let u := span pathChar s t
  guard (atC s u == '/' && pathChar (atC s (u+1)))
  let j := span pathChar s (u+1)
  let k := pathTail s (s.size - j) j
  return (k, paintPath p s k (k-i) i [])

def paths (o : Options) (r : Run) : Run := pass (pathM (pathInk o)) r

private structure ProcInk where
  name : Ink
  bracket : Ink
  pid : Ink

private def procInk (o : Options) : ProcInk :=
  { name := o.paint "processes.name" "33", bracket := o.paint "processes.bracket" "31"
    pid := o.paint "processes.id" "36" }

private def procChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-' || c == '/'

private def procM (p : ProcInk) (s : Chars) (i : Nat) : Option (Nat × Run) := do
  let j ← if atC s i == '(' then do
      let t := span (fun c => procChar c || c == ' ' || c == '.' || c == '+' || c == ':') s (i+1)
      guard (t > i+1 && atC s t == ')')
      pure (t+1)
    else do
      guard (procChar (atC s i) && (i == 0 || !procChar (atC s (i-1))))
      pure (span procChar s i)
  guard (atC s j == '[')
  let k := span Char.isDigit s (j+1)
  guard (k > j+1 && atC s k == ']')
  return (k+1, [p.name (sub s i j), p.bracket "[", p.pid (sub s (j+1) k), p.bracket "]"])

def processes (o : Options) (r : Run) : Run := pass (procM (procInk o)) r

private structure IpInk where
  num : Ink
  letter : Ink
  sep : Ink

private def ipInk (o : Options) : IpInk :=
  { num := o.paint "ip_addresses.number" "3;34", letter := o.paint "ip_addresses.letter" "3;35"
    sep := o.paint "ip_addresses.separator" "31" }

-- Both IP grammars find non-overlapping candidates *before* validating
-- their values. An empty paint list advances past a rejected candidate
-- without splitting the pending plain text.
private def scanIpAux (m : Matcher) (s : Chars) : Nat → Nat → Nat → Run → Run
  | 0, _, start, acc => (addPlain s start s.size acc).reverse
  | fuel+1, i, start, acc =>
    if i >= s.size then (addPlain s start s.size acc).reverse
    else match m s i with
      | some (j, []) => scanIpAux m s fuel j start acc
      | some (j, ps) => scanIpAux m s fuel j j (ps.reverseAux (addPlain s start i acc))
      | none => scanIpAux m s fuel (i+1) start acc

private def ipPass (m : Matcher) (r : Run) : Run :=
  plainMap (fun line =>
    let s := line.toList.toArray
    scanIpAux m s s.size 0 0 []) r

private def digitsEnd (s : Chars) (i n : Nat) : Option Nat := do
  let j := spanAux Char.isDigit s n i
  guard (j > i)
  return j

private def maskEnd (s : Chars) (i n : Nat) (boundary : Bool) : Nat :=
  if atC s i == '/' then
    let j := spanAux Char.isDigit s n (i+1)
    if j > i+1 && (!boundary || !word (atC s j)) then j else i
  else i

private def maskPaint (p : IpInk) (s : Chars) (base stop : Nat) : Run :=
  if stop == base then [] else [p.sep "/", p.num (sub s (base+1) stop)]

private def ipv4M (p : IpInk) (s : Chars) (i : Nat) : Option (Nat × Run) := do
  guard ((atC s i).isDigit && (i == 0 || !word (atC s (i-1))))
  let a ← digitsEnd s i 3
  guard (atC s a == '.')
  let b ← digitsEnd s (a+1) 3
  guard (atC s b == '.')
  let c ← digitsEnd s (b+1) 3
  guard (atC s c == '.')
  let d ← digitsEnd s (c+1) 3
  guard (!word (atC s d))
  let e := maskEnd s d 2 true
  let fields := [sub s i a, sub s (a+1) b, sub s (b+1) c, sub s (c+1) d]
  if fields.any (fun t => t.toNat?.getD 256 > 255) || (e > d && (sub s (d+1) e).toNat?.getD 33 > 32) then
    return (e, [])
  return (e, (fields.map p.num).intersperse (p.sep ".") ++ maskPaint p s d e)

private def hexChar (c : Char) : Bool :=
  c.isDigit || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F')

private def groupCount (side : String) : Option Nat :=
  if side.isEmpty then some 0
  else
    let fields := side.splitOn ":"
    if fields.all (fun v => !v.isEmpty && v.length <= 4 && v.toList.all hexChar) then
      some fields.length
    else none

-- A double colon must replace at least one field. The classifier does not
-- highlight a bare "::" without an address digit/letter on either side.
private def valid6 (s : String) : Bool :=
  if s == "::" then false
  else match s.splitOn "::" with
    | [single] => groupCount single == some 8
    | [left, right] =>
      match groupCount left, groupCount right with
      | some a, some b => a+b < 8
      | _, _ => false
    | _ => false

-- In IPv6's terminal dotted form, each decimal octet must be in its
-- canonical spelling; standalone IPv4, by contrast, allows leading zeros.
private def validV6Candidate (base : String) : Bool :=
  if !(base.contains '.') then valid6 base
  else
    let groups := base.splitOn ":"
    let quad := (groups.getLastD "").splitOn "."
    quad.length == 4 && quad.all (fun octet =>
      !octet.isEmpty && octet.length <= 3 && octet.toList.all Char.isDigit &&
      (octet.length == 1 || !octet.startsWith "0") && octet.toNat?.getD 256 <= 255) &&
      valid6 (String.intercalate ":" (groups.dropLast ++ ["0", "0"]))

private def ipv6M (p : IpInk) (s : Chars) (i : Nat) : Option (Nat × Run) := do
  let basic := fun c => hexChar c || c == ':' || c == '.'
  guard (basic (atC s i))
  let j := span basic s i
  if j-i < 3 then return (j, [])
  let e := maskEnd s j 3 false
  if j-i > 45 then return (e, [])
  let base := sub s i j
  if !(base.contains ':' && validV6Candidate base) then return (e, [])
  let parts := base.toList.map fun c =>
    let ink := if c.isDigit then p.num else if hexChar c then p.letter else p.sep
    ink (String.singleton c)
  return (e, parts ++ maskPaint p s j e)

def ips (o : Options) (r : Run) : Run :=
  let p := ipInk o
  ipPass (ipv4M p) (ipPass (ipv6M p) r)

end Spin.Net

