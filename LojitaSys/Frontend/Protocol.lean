import LojitaCtx.Posix.Types
import LojitaSys.Scope.ScopedPath
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Ui.Base
namespace LojitaSys.Frontend.Protocol

open LojitaCtx.Posix LojitaSys.Scope.ScopedPath LojitaSys.Chassis.JsonRpc

abbrev Slug := { p : ScopedRelPath // p.tail = [] ∧ p.hasHiddenSegment = false }
abbrev SourcePath := { p : ScopedRelPath // p.hasHiddenSegment = false }

def slug? (s : String) : Option Slug := do
  guard (s.utf8ByteSize ≤ 64 && s.toList.head?.any Char.isAlphanum && LojitaSys.Ui.Base.safeRel s)
  let p ← ScopedRelPath.ofString s
  if h : p.tail = [] ∧ p.hasHiddenSegment = false then some ⟨p, h⟩ else none

def validHash (s : String) : Bool :=
  s.length == 64 && s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

private def hex (b : UInt8) : Option Nat :=
  if b >= 48 && b <= 57 then some (b.toNat - 48)
  else if b >= 65 && b <= 70 then some (b.toNat - 55)
  else if b >= 97 && b <= 102 then some (b.toNat - 87)
  else none

-- Decode each URI component exactly once, never turning an escape into a separator.
private def unquote (acc : Bytes) : Bytes → Option Bytes
  | [] => some acc.reverse
  | 37 :: a :: b :: rest => do
    let x ← hex a
    let y ← hex b
    unquote (UInt8.ofNat (16*x+y) :: acc) rest
  | 37 :: _ => none
  | c :: rest => unquote (c :: acc) rest

def nameBytesOk (seg : Bytes) : Bool :=
  !seg.isEmpty && seg.length ≤ 255 && seg.head? != some 46 &&
  seg.all (fun b => b >= 32 && b != 127 && b != 47 && b != 92) &&
  (String.fromUTF8? seg.toByteArray).isSome

def sourcePath? (parts : List String) : Option SourcePath := do
  let segs ← parts.mapM (fun s => unquote [] (utf8Bytes s))
  guard (segs.all nameBytesOk)
  let p ← ScopedRelPath.ofBytes (joinSlashBytes segs)
  if h : p.hasHiddenSegment = false then some ⟨p, h⟩ else none

inductive Route where
  | page | status | threads | create
  | thread (n : Slug) | file (n : Slug) (path : SourcePath)
  | run (n : Slug) | abort (n : Slug)

private def requirePath {α : Type} : Option α → Except Nat α
  | some x => .ok x
  | none => .error 400

def route (method target : String) : Except Nat Route := do
  let slug := fun s => requirePath (slug? s)
  if method != "GET" && method != "POST" then throw 405
  match method, target.splitOn "/" with
  | "GET", ["", ""] => return .page
  | "GET", ["","api","status"] => return .status
  | "GET", ["","api","threads"] => return .threads
  | "POST", ["","api","threads"] => return .create
  | "GET", ["","api","thread",n] => return .thread (← slug n)
  | "GET", "" :: "api" :: "file" :: n :: parts =>
      return .file (← slug n) (← requirePath (sourcePath? parts))
  | "POST", ["","api","thread",n,"run"] => return .run (← slug n)
  | "POST", ["","api","thread",n,"abort"] => return .abort (← slug n)
  | _, _ => throw 404

theorem route_safety {method target} {n : Slug} {p : SourcePath}
    (_h : route method target = .ok (.file n p)) :
    n.val.tail = [] ∧ n.val.hasHiddenSegment = false ∧ p.val.hasHiddenSegment = false :=
  ⟨n.property.1, n.property.2, p.property⟩

abbrev Fields := List (String × String)

def field? (fs : Fields) (key : String) : Option String :=
  (fs.find? (fun f => f.1 == key)).map Prod.snd

def maxBody := 65536
def maxHead := 8192

structure Request where
  method : String
  target : String
  body : Bytes

inductive Packet where
  | more | error (code : Nat) | ready (req : Request)

private def cutHead (left : Nat) (acc : Bytes) : Bytes → Except Nat (Option (Bytes × Bytes))
  | 13 :: 10 :: 13 :: 10 :: rest => .ok (some (acc.reverse, rest))
  | [] => .ok none
  | b :: rest => if left == 0 then .error 431 else cutHead (left-1) (b::acc) rest

private def header? (l : String) : Option (String × String) := do
  let (k,v) ← splitFirstByte 58 (utf8Bytes l)
  guard (!k.isEmpty && k.all (fun b => (bytesToString [b]).toList.all
    (fun c => c.isAlphanum || c == '-') && b < 128))
  guard (v.all (fun b => (b >= 32 && b != 127) || b == 9))
  return (bytesToString (lowerAsciiBytes k), bytesToString (trimBytes v))

private def localHost (v : String) (port : Nat) : Bool :=
  ["localhost","127.0.0.1"].any (fun host => v == host ++ ":" ++ toString port || v == host)

-- No keep-alive/pipelining, transfer encodings, duplicate fields or cross-origin mutations.
private def fromHead (port : Nat) (head body : Bytes) : Packet := Id.run do
  let (line :: lines) := (bytesToString head).splitOn "\r\n" | return .error 400
  let [meth,path,ver] := line.splitOn " " | return .error 400
  if ver != "HTTP/1.1" && ver != "HTTP/1.0" then return .error 400
  if path.utf8ByteSize > 4096 || !path.startsWith "/" then return .error 400
  let some hs := lines.mapM header? | return .error 400
  if (hs.map Prod.fst).eraseDups.length != hs.length then return .error 400
  if !(field? hs "host").any (localHost · port) then return .error 403
  if (field? hs "transfer-encoding").isSome then return .error 400
  if let some origin := field? hs "origin" then
    if origin != "http://" ++ (field? hs "host").getD "" then return .error 403
  if (field? hs "sec-fetch-site") == some "cross-site" then return .error 403
  let len := field? hs "content-length"
  if meth == "POST" && len.isNone then return .error 411
  let sz := len.getD "0"
  if sz.length > 10 then return .error 413
  let some n := sz.toNat? | return .error 400
  if n > maxBody then return .error 413
  if meth == "POST" && n != 0 then
    let mime := (((field? hs "content-type").getD "").toLower.splitOn ";").headD ""
    if mime.trimAscii.toString != "application/json" then return .error 415
  if meth == "GET" && n != 0 then return .error 400
  if body.length < n then return .more
  if body.length > n then return .error 400
  return .ready ⟨meth,path,body⟩

def parseHttpRequest (port : Nat) (buf : Bytes) : Packet :=
  match cutHead maxHead [] buf with
  | .error c => .error c
  | .ok none => if buf.length > maxHead then .error 431 else .more
  | .ok (some (h,b)) => fromHead port h b

-- The API accepts flat string dictionaries. Reject junk, duplicate keys, bad UTF-8
-- and ill-formed escapes rather than applying defaults to malformed fields.
private def ws (b : UInt8) := b == 32 || b == 9 || b == 13 || b == 10
private def quad (a b c d : UInt8) : Option Nat := do
  return (← hex a)*4096 + (← hex b)*256 + (← hex c)*16 + (← hex d)

private def chars (acc : Bytes) : Bytes → Option (String × Bytes)
  | 34 :: rest => do return (← String.fromUTF8? acc.reverse.toByteArray, rest)
  | 92 :: 117 :: a :: b :: c :: d :: rest => do
    let n ← quad a b c d
    if 0xd800 ≤ n && n ≤ 0xdbff then
      let 92 :: 117 :: e :: f :: g :: h :: tail := rest | none
      let lo ← quad e f g h
      guard (0xdc00 ≤ lo && lo ≤ 0xdfff)
      let bytes := utf8Bytes (String.singleton (Char.ofNat (65536+(n-0xd800)*1024+lo-0xdc00)))
      chars (bytes.reverse ++ acc) tail
    else
      guard (!(0xdc00 ≤ n && n ≤ 0xdfff))
      chars ((utf8Bytes (String.singleton (Char.ofNat n))).reverse ++ acc) rest
  | 92 :: e :: rest => do
    let b ← match e with
      | 34 | 47 | 92 => some e
      | 98 => some 8 | 102 => some 12 | 110 => some 10 | 114 => some 13 | 116 => some 9
      | _ => none
    chars (b :: acc) rest
  | b :: rest => if b >= 32 && b != 92 then chars (b :: acc) rest else none
  | [] => none

private def pairs (acc : Fields) (rem : Bytes) : Nat → Option Fields
  | 0 => none
  | k+1 => do
    let 34 :: rest := rem.dropWhile ws | none
    let (name,r) ← chars [] rest
    guard ((field? acc name).isNone)
    let 58 :: r := r.dropWhile ws | none
    let 34 :: r := r.dropWhile ws | none
    let (value,r) ← chars [] r
    let acc := (name,value) :: acc
    match r.dropWhile ws with
    | 125 :: tail => if (tail.dropWhile ws).isEmpty then some acc else none
    | 44 :: tail => pairs acc tail k
    | _ => none

def dictionary (body : Bytes) : Option Fields := do
  let 123 :: tail := body.dropWhile ws | none
  match tail.dropWhile ws with
  | 125 :: rest => if (rest.dropWhile ws).isEmpty then some [] else none
  | rest => pairs [] rest 16

structure RunInput where
  prompt : String
  role : String
  branchMode : String
  sessionMode : String
  taskKey : String
  closureHash : String
  backend : String

def runInput? (body : Bytes) (defaultHash : String) : Option RunInput := do
  let f ← dictionary body
  let prompt ← field? f "prompt"
  let get := fun k d => (field? f k).getD d
  let r : RunInput := ⟨prompt, get "role" "sys_integrator", get "branchMode" "solve",
    get "sessionMode" "fresh", get "taskKey" "", get "closureHash" defaultHash, get "backend" "codex"⟩
  guard (!prompt.trimAscii.isEmpty && !prompt.contains (Char.ofNat 0) && (slug? r.role).isSome &&
    (r.branchMode == "solve" || r.branchMode == "refute") &&
    (r.sessionMode == "fresh" || r.sessionMode == "resume") &&
    (r.taskKey.isEmpty || (slug? r.taskKey).isSome) && validHash r.closureHash &&
    (r.backend == "codex" || r.backend == "agy" || r.backend == "mock"))
  return r

def obj (fs : List (String × JVal)) : JVal := .obj (fs.map (fun (k,v) => (utf8Bytes k,v)))
def js (s : String) : JVal := .str (utf8Bytes s)
def jn (n : Nat) : JVal := .num (natToBytes n)

def reason : Nat → String
  | 200 => "OK" | 201 => "Created" | 202 => "Accepted" | 400 => "Bad Request"
  | 403 => "Forbidden" | 404 => "Not Found" | 405 => "Method Not Allowed"
  | 409 => "Conflict" | 411 => "Length Required" | 413 => "Content Too Large"
  | 415 => "Unsupported Media Type" | 431 => "Request Header Fields Too Large"
  | 503 => "Service Unavailable" | _ => "Internal Server Error"

structure Reply where
  code : Nat
  mime : String
  body : Bytes

def json (code : Nat) (value : JVal) : Reply := ⟨code,"application/json; charset=utf-8",renderJVal value⟩
def fail (code : Nat) (msg : String) : Reply := json code (obj [("ok",.bool false),("error",js msg)])

def Reply.wire (r : Reply) : Bytes :=
  utf8Bytes ("HTTP/1.1 " ++ toString r.code ++ " " ++ reason r.code ++ "\r\nContent-Type: " ++
    r.mime ++ "\r\nContent-Length: " ++ toString r.body.length ++
    "\r\nConnection: close\r\nCache-Control: no-store\r\nX-Content-Type-Options: nosniff\r\nX-Frame-Options: DENY\r\nReferrer-Policy: no-referrer\r\n" ++
    "Content-Security-Policy: default-src 'none'; connect-src 'self'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; img-src data:; base-uri 'none'; frame-ancestors 'none'; form-action 'none'\r\n\r\n") ++ r.body

def checks : List Bool :=
  let parse := fun s => parseHttpRequest 8787 (utf8Bytes s)
  let post := "POST /api/threads HTTP/1.1\r\nHost: localhost:8787\r\nContent-Type: application/json\r\nContent-Length: 2\r\n\r\n"
  [match parse (post ++ "{") with | .more => true | _ => false,
   match parse (post ++ "{}") with | .ready r => r.body == utf8Bytes "{}" | _ => false,
   match parse (post ++ "{}x") with | .error 400 => true | _ => false,
   match parse "GET / HTTP/1.1\r\nHost: remote.invalid\r\n\r\n" with | .error 403 => true | _ => false,
   (sourcePath? ["lib","A%20B.lean"]).isSome,
   ["..","%2E%2e",".hidden","%2f","%00",""].all (fun s => (sourcePath? [s,"x"]).isNone),
   (slug? "thread-1").isSome && (slug? "a/b").isNone,
   (dictionary (utf8Bytes "{\"x\":\"\\u03bb\\n\"}")).any (fun f => field? f "x" == some "λ\n"),
   (dictionary (utf8Bytes "{\"x\":\"a\",\"x\":\"b\"}")).isNone,
   (dictionary (utf8Bytes "{\"x\":\"\\z\"}")).isNone]

end LojitaSys.Frontend.Protocol
