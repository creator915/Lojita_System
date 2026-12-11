import Rhit.Types
namespace Rhit.Log

open Rhit.Types

-- A slice keeps the cursor on the original string. Consuming a delimiter
-- fails at end of input; an empty field *followed by* a delimiter is fine.
private def cut (s : String.Slice) (delimiter : Char) :
    Option (String.Slice × String.Slice) := do
  let tail := s.dropWhile (fun c : Char => c != delimiter)
  guard (!tail.isEmpty)
  return (s.takeWhile (fun c : Char => c != delimiter), tail.drop 1)

private def unsigned (s : String.Slice) (limit : Nat) : Option Nat := do
  let n ← (if s.startsWith "+" then (s.drop 1).toString else s.toString).toNat?
  guard (n ≤ limit)
  return n

private def quoted (s : String.Slice) : Option (String.Slice × String.Slice) := do
  let (_, body) ← cut s '"'
  cut body '"'

private def monthNumber : String → Option Nat
  | "Jan" => some 1
  | "Feb" => some 2
  | "Mar" => some 3
  | "Apr" => some 4
  | "May" => some 5
  | "Jun" => some 6
  | "Jul" => some 7
  | "Aug" => some 8
  | "Sep" => some 9
  | "Oct" => some 10
  | "Nov" => some 11
  | "Dec" => some 12
  | _ => none

private def digits (width : Nat) (s : String) : Option Nat := do
  guard (s.length == width)
  s.toNat?

private structure Stamp where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat

private def parseStamp (s : String.Slice) : Option Stamp := do
  -- Keep the local clock as written; the optional zone is not interpreted.
  let field := fun offset n => ((s.drop offset).take n).toString
  let year ← digits 4 (field 7 4)
  let month ← monthNumber (field 3 3)
  let day ← digits 2 (field 0 2)
  let hour ← digits 2 (field 12 2)
  let minute ← digits 2 (field 15 2)
  let second ← digits 2 (field 18 2)
  guard (0 < day && day ≤ 31 && hour < 24 && minute < 60 && second < 60)
  return { year, month, day, hour, minute, second }

private def methodName : String → String
  | "GET" => "GET"
  | "HEAD" => "HEAD"
  | "POST" => "POST"
  | "PUT" => "PUT"
  | "DELETE" => "DELETE"
  | "CONNECT" => "CONNECT"
  | "OPTIONS" => "OPTIONS"
  | "TRACE" => "TRACE"
  | "PATCH" => "PATCH"
  | "none" => "none"
  | _ => "other"

private def requestParts (s : String.Slice) : String × String :=
  let (method, target) := match cut s ' ' with
    | none => ("none", s)
    | some (m, rest) => (methodName m.toString, rest)
  (method, (target.takeWhile (fun c : Char => c != ' ' && c != '?')).toString)

private def readHit (line : String) : Option { h : Hit // h.raw = line } := do
  let (addr, preamble) ← cut line.toSlice ' '
  let bracket := preamble.dropWhile (fun c : Char => c != '[')
  guard (!bracket.isEmpty)
  let (clock, rest) ← cut (bracket.drop 1) ']'
  let stamp ← parseStamp clock
  let (request, rest) ← quoted rest
  guard (rest.startsWith " ")
  let (statusField, rest) ← cut (rest.drop 1) ' '
  let status ← unsigned statusField 65535
  let (sizeField, rest) ← cut rest ' '
  let bytes ← unsigned sizeField 18446744073709551615
  let (ref, _) ← quoted rest
  let (method, path) := requestParts request
  return ⟨{
    year := stamp.year, month := stamp.month, day := stamp.day
    hour := stamp.hour, minute := stamp.minute, second := stamp.second
    ip := addr.toString, method, path, status := toString status, bytes
    referer := ref.toString, raw := line
  }, rfl⟩

def parse (line : String) : Option Hit :=
  (readHit line).map Subtype.val

theorem parse_raw {line : String} {h : Hit} (ok : parse line = some h) : h.raw = line := by
  unfold parse at ok
  cases e : readHit line with
  | none => rw [e] at ok; cases ok
  | some v => rw [e] at ok; cases ok; exact v.property

-- These exporters surround values with literal quotes. In particular they
-- do not turn a single backslash in the log into two backslashes.
private def wrap (s : String) : String := "\"" ++ s ++ "\""

private def csvHeader : String :=
  "date,time,remote address,method,path,status,bytes sent,referer\n"

private def csvLine (h : Hit) : String :=
  ",".intercalate [h.date, h.time, h.ip, h.method, wrap h.path, h.status,
    toString h.bytes, wrap h.referer] ++ "\n"

private def memberLine (key value : String) : String :=
  "    " ++ wrap key ++ ": " ++ value

private def jsonObject (h : Hit) : String :=
  "  {\n" ++ ",\n".intercalate [
    memberLine "date" (wrap h.date),
    memberLine "time" (wrap h.time),
    memberLine "remote_addr" (wrap h.ip),
    memberLine "method" (wrap h.method),
    memberLine "path" (wrap h.path),
    memberLine "status" (wrap h.status),
    memberLine "bytes_sent" (toString h.bytes),
    memberLine "referer" (wrap h.referer)] ++ "\n  }"

def exportHits (output : String) (hits : List Hit) : String :=
  match output with
  | "raw" => hits.foldl (fun acc h => acc ++ h.raw) ""
  | "csv" => hits.foldl (fun acc h => acc ++ csvLine h) csvHeader
  | "json" => match hits with
    | [] => "[\n]\n"
    | h :: hs =>
      hs.foldl (fun acc hit => acc ++ ",\n" ++ jsonObject hit) ("[\n" ++ jsonObject h) ++ "\n]\n"
  | _ => ""

theorem exportHits_raw (hits : List Hit) :
    exportHits "raw" hits = String.join (hits.map Hit.raw) := by
  change hits.foldl (fun acc h => acc ++ h.raw) "" = _
  simp [String.join, List.foldl_map]

end Rhit.Log
