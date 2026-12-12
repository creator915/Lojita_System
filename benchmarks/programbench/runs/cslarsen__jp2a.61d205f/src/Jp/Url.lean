import LojitaCtx.Posix.Types
namespace Jp.Url
open LojitaCtx.Posix

def isUrl (s : String) : Bool :=
  ["http://","https://","ftp://","ftps://","tftp://","file://"].any (s.startsWith ·)

def unhex (x : UInt8) : Nat :=
  let i := x.toNat
  if i ≥ 48 && i ≤ 57 then i-48
  else if i ≥ 97 && i ≤ 102 then i-87
  else if i ≥ 65 && i ≤ 70 then i-55 else 16

def unescape : Bytes → Bytes
  | 37 :: a :: b :: xs =>
    if unhex a < 16 && unhex b < 16 then
      UInt8.ofNat (16 * unhex a + unhex b) :: unescape xs
    else 37 :: unescape (a::b::xs)
  | x :: xs => x :: unescape xs
  | [] => []

def fileName (s : String) : Bytes :=
  let name := (s.drop 7).toString
  let path := if name.startsWith "localhost/" || name.startsWith "127.0.0.1/" then
      (name.drop 9).toString else name
  if !path.startsWith "/" then [] else
    unescape ((path.takeWhile (fun c => c != '?' && c != '#')).toString.toUTF8.data.toList)

structure Target where
  host : String
  port : Nat
  authority : String
  path : String
  deriving Inhabited

def target (s : String) : Target :=
  let u := ((s.dropWhile (· != ':')).drop 3).toString
  let auth := (u.takeWhile fun c => c != '/' && c != '?' && c != '#').toString
  let hp := auth.splitOn ":"
  let host := hp.headD ""
  let port := ((hp[1]?.getD "").toNat?).getD 80
  let path := ((u.drop auth.length).takeWhile (· != '#')).toString
  ⟨host,port,auth,if path.startsWith "/" then path else "/" ++ path⟩

def address (t : Target) : Option Nat := do
  if t.host == "localhost" then return 0x7f000001
  let xs := t.host.splitOn "."
  if xs.length != 4 then return ← none
  let mut ip := 0
  for s in xs do
    let some n := s.toNat? | return ← none
    if n > 255 then return ← none
    ip := ip*256+n
  return ip

def request (t : Target) :=
  s!"GET {t.path} HTTP/1.1\r\nHost: {t.authority}\r\nAccept: */*\r\n\r\n"

def connectionLog (t : Target) (step : Nat) (ok : Bool) : String :=
  let ip := if t.host == "localhost" then "127.0.0.1" else t.host
  let start := s!"*   Trying {ip}:{t.port}...\n"
  if ok then start ++ s!"* Connected to {t.host} ({ip}) port {t.port} (#{step})\n> " ++ request t
  else start ++ s!"* connect to {ip} port {t.port} failed: Connection refused\n* Failed to connect to {t.host} port {t.port} after 0 ms: Connection refused\n* Closing connection {step}\n"

def parseResponse (b : ByteArray) (step : Nat) (t : Target) :
    String × Option String × ByteArray := Id.run do
  let mut stop := 0
  for i in [3:b.size] do
    if b[i]! == 10 && b[i-1]! == 13 && b[i-2]! == 10 && b[i-3]! == 13 then
      stop := i+1
      break
  if stop == 0 then return ("",none,ByteArray.empty)
  let head := (String.fromUTF8? (b.extract 0 (stop-4))).getD ""
  let status := (((head.splitOn " ")[1]?.getD "").toNat?).getD 0
  let mut log := "* Mark bundle as not supporting multiuse\n"
  let mut redirect := none
  for line in head.splitOn "\r\n" do
    log := log ++ "< " ++ line ++ "\r\n"
    if status ≥ 300 && status < 400 && line.toLower.startsWith "location:" then
      let dest := (line.drop 9).toString.trimAscii.toString
      if dest.startsWith "/" then redirect := some ("http://" ++ t.authority ++ dest)
      else if dest.startsWith "http://" then redirect := some dest
      else redirect := some ("http://" ++ t.authority ++ "/" ++ dest)
  if status ≥ 400 then log := log ++ s!"* The requested URL returned error: {status}\n"
  else log := log ++ "< \r\n"
  log := log ++ s!"* Closing connection {step}\n"
  return (log,redirect,if status ≥ 400 then ByteArray.empty else b.extract stop b.size)

end Jp.Url
