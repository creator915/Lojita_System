import Md.Types
namespace Md.InlineUrl

def wideWS (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || [32,133,160,5760,8232,8233,8239,8287,12288].contains n ||
    (8192 ≤ n && n ≤ 8202)

def trimWide (s : String) := String.ofList (((s.toList.dropWhile wideWS).reverse.dropWhile wideWS).reverse)

def cut (s : String) (c : Char) : String × Option String :=
  let cs := s.toList
  let a := cs.takeWhile (· != c)
  match cs.drop a.length with
  | [] => (s, none)
  | _ :: b => (String.ofList a, some (String.ofList b))

private def alpha (b : Nat) : Bool := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)
private def digit (b : Nat) : Bool := 48 ≤ b && b ≤ 57
private def unreserved (b : Nat) := alpha b || digit b || [45,46,95,126].contains b
private def hexChar (n : Nat) := Char.ofNat (if n < 10 then 48+n else 55+n)
private def pct (s : String) (b : UInt8) : String := ((s.push '%').push (hexChar (b.toNat/16))).push (hexChar (b.toNat%16))

private def encBytes (bytes : List UInt8) (allowed : Nat → Bool) :=
  bytes.foldl (fun s b => if allowed b.toNat then s.push (Char.ofNat b.toNat) else pct s b) ""

private def valHex (b : UInt8) : Option Nat :=
  let n := b.toNat
  if digit n then some (n-48) else if 65 ≤ n && n ≤ 70 then some (n-55)
  else if 97 ≤ n && n ≤ 102 then some (n-87) else none

private def unpctAux (plus : Bool) : List UInt8 → List UInt8 → Option (List UInt8)
  | [], acc => some acc.reverse
  | 37 :: a :: b :: bs, acc => do
    let u ← valHex a
    let v ← valHex b
    unpctAux plus bs ((u*16+v).toUInt8 :: acc)
  | 37 :: _, _ => none
  | b :: bs, acc => unpctAux plus bs ((if plus && b == 43 then 32 else b) :: acc)

private def unpct (s : String) (plus := false) := unpctAux plus s.toUTF8.data.toList []

private def inAscii (s : String) (b : Nat) := b < 128 && s.toList.contains (Char.ofNat b)
private def pathAllowed (b : Nat) := unreserved b || inAscii "$&+,/:;=@" b
private def fragAllowed (b : Nat) := pathAllowed b || inAscii "!()*?" b
private def canKeep (b : Nat) := pathAllowed b || inAscii "!%&'()*@[]" b

private def pathPart (s : String) (fragment := false) : Option String := do
  let bytes ← unpct s
  if s.toList.all (fun c => canKeep c.toNat || (fragment && c == '?')) then return s
  return encBytes bytes (if fragment then fragAllowed else pathAllowed)

private def queryAtom (s : String) :=
  match unpct s true with
  | some bs => encBytes bs unreserved
  | none => s.replace "+" "%20"

private def queryPart (s : String) :=
  String.intercalate "&" ((s.splitOn "&").map fun pair =>
    let (k,v) := cut pair '='
    queryAtom k ++ (v.map (("=" ++ ·) ∘ queryAtom)).getD "")

private def listLastSep (s : String) (sep : Char) : Option (String × String) :=
  let cs := s.toList.reverse
  let last := cs.takeWhile (· != sep)
  match cs.drop last.length with
  | [] => none
  | _ :: front => some (String.ofList front.reverse, String.ofList last.reverse)

private def authorityPart (input : String) : Option String := do
  let userHost := listLastSep input '@'
  let (ui,host) := match userHost with | some (u,h) => (some u,h) | none => (none,input)
  let mut user := ""
  if let some u := ui then
    if !(u.toList.all fun c => unreserved c.toNat || inAscii "!$&'()*+,;=:%@" c.toNat) then none
    let (name,pass) := cut u ':'
    let allowed := fun b => unreserved b || inAscii "$&+,;=" b
    user := encBytes (← unpct name) allowed
    if let some p := pass then user := user ++ ":" ++ encBytes (← unpct p) allowed
    user := user ++ "@"
  if host.startsWith "[" then
    let some (_,tailS) := listLastSep host ']' | none
    if tailS != "" && (!tailS.startsWith ":" || !(tailS.toList.drop 1).all (fun c => digit c.toNat)) then none
  else if let some (_,portS) := listLastSep host ':' then
    if !portS.toList.all (fun c => digit c.toNat) then none
  let okay := fun n => unreserved n || inAscii "!$&'()*+,;=:[<>\" ]" n
  if host.toList.any (fun c => c == ' ' || (c.toNat < 128 && c != '%' && !(okay c.toNat))) then none
  let bs ← unpct host
  if host.contains '%' then
    let pieces := (host.splitOn "%").drop 1
    if pieces.any (fun piece =>
      match piece.toUTF8.data.toList with
      | a :: b :: _ =>
        let n := (valHex a).getD 0 * 16 + (valHex b).getD 0
        n < 128 && n != 37
      | _ => true) then none
  return user ++ encBytes bs (fun n => okay n && n != 32)

structure Url where
  scheme : String := ""
  authority : String := ""
  slash2 : Bool := false
  path : String := ""
  opaquePart : String := ""
  query : Option String := none
  fragment : String := ""
  deriving Inhabited

private def hasScheme (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => alpha c.toNat && cs.all (fun d => alpha d.toNat || digit d.toNat || inAscii "+-." d.toNat)

def parse (s : String) (recodeQuery := true) : Option Url := do
  let (headF,frag) := cut s '#'
  if headF.toList.any (fun c => c.toNat < 32 || c.toNat == 127) then none
  let (main,q) := cut headF '?'
  let (first,after) := cut main ':'
  let (sch,rest) := match after with
    | some r => if hasScheme first then (first.toLower,r) else ("",main)
    | none => ("",main)
  let frag' ← pathPart (frag.getD "") true
  let u : Url := { scheme := sch, query := if recodeQuery then q.map queryPart else q, fragment := frag' }
  if sch != "" && rest != "" && !rest.startsWith "/" then return { u with opaquePart := rest }
  if sch == "" && (cut rest '/').1.contains ':' then none
  if rest.startsWith "//" && (sch != "" || !rest.startsWith "///") then
    let (authority,path) := cut (String.ofList (rest.toList.drop 2)) '/'
    let authority ← authorityPart authority
    let path' ← pathPart ((path.map ("/" ++ ·)).getD "")
    return { u with authority, slash2 := true, path := path' }
  let path' ← pathPart rest
  return { u with path := path' }

private def form (u : Url) :=
  (if u.scheme != "" then u.scheme ++ ":" else "") ++
  (if u.opaquePart != "" then u.opaquePart else
    (if u.authority != "" || (u.slash2 && u.scheme != "") then "//" ++ u.authority else "") ++ u.path) ++
  ((u.query.map ("?" ++ ·)).getD "") ++ (if u.fragment == "" then "" else "#" ++ u.fragment)

private def normPath (path : String) :=
  if path == "" then "" else
  let pieces := (path.splitOn "/").drop (if path.startsWith "/" then 1 else 0)
  let stack := pieces.foldl (fun (acc : List String) p =>
    if p == "." then acc else if p == ".." then acc.drop 1 else p :: acc) []
  let finalDot := [".",".."].contains (pieces.getLast?.getD "")
  "/" ++ String.intercalate "/" (stack.reverse ++ (if finalDot then [""] else []))

private def resolve (base u : Url) : Url := Id.run do
  if u.opaquePart != "" then return u
  if u.scheme != "" || u.authority != "" then
    return { u with scheme := if u.scheme == "" then base.scheme else u.scheme, path := normPath u.path }
  if u.path == "" then
    return { base with path := normPath base.path, query := u.query.orElse (fun _ => base.query.filter (· != "")),
                       fragment := if u.query.isNone && u.fragment == "" then base.fragment else u.fragment }
  let front := if u.path.startsWith "/" then "" else (((listLastSep base.path '/').map (fun p => p.1 ++ "/")).getD "/")
  return { base with path := normPath (front ++ u.path), query := u.query, fragment := u.fragment, opaquePart := "" }

def baseUrl (d : String) : Option Url := do
  if d == "" then none
  if let some u := parse d false then
    if u.authority != "" then return u
  let u ← parse ("http://" ++ d) false
  if u.authority == "" then none
  return u

def markdownUrl (s : String) : String :=
  s.toList.foldl (fun acc c =>
    if " ()[]<>\n\r\t".toList.contains c then pct acc c.toNat.toUInt8 else acc.push c) ""

def apply (domain raw : String) : String := Id.run do
  let s := trimWide raw
  if s == "#" then return "#"
  let some u := parse s | return markdownUrl s
  let u := match baseUrl domain with | none => u | some b => resolve b u
  return markdownUrl (form u)

end Md.InlineUrl
