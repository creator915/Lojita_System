import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Ws.SystemAccess
import Ws.Location
import Ws.Transport
namespace Ws.Http
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ws.SystemAccess Ws.Location Ws.Transport

def readHeader (acc : List String) : Bytes → Nat → List String × Bytes
  | bs,0 => (acc.reverse,bs)
  | bs,n+1 =>
    let first := bs.takeWhile (· != 10)
    let rest := bs.drop (first.length+1)
    let s := (decode first).trimAscii.toString
    if s.isEmpty then (acc.reverse,rest) else readHeader (s::acc) rest n

def header (lines : List String) (key : String) :=
  let h := (lines.find? (fun s => s.toLower.startsWith (key ++ ":"))).getD ""
  (h.drop (key.length+1)).toString.trimAscii.toString

def unchunk (acc : List Bytes) (data : Bytes) : Nat → Bytes
  | 0 => acc.reverse.flatten
  | n+1 =>
    let num := data.takeWhile (· != 10)
    let len := (decode num).toList.takeWhile Char.isAlphanum |>.foldl (fun i c =>
      i*16 + if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87) 0
    if len == 0 then acc.reverse.flatten else
      let rest := data.drop (num.length+1)
      unchunk (rest.take len :: acc) (rest.drop (len+2)) n

abbrev Cursor := String × Nat
abbrev Step := Cursor ⊕ Response

def parseResponse (u : Url) (count : Nat) (bs : Bytes) : Step × Bool := Id.run do
  let (lines,data) := readHeader [] bs (bs.length+1)
  let status := (((lines.headD "").splitOn " ")[1]?.getD "").toNat?.getD 0
  let loc := header lines "location"
  if [301,302,303,307,308].contains status && !loc.isEmpty then
    if count ≥ 9 then return (.inr (.error (u.err "stopped after 10 redirects")),false)
    return (.inl (resolve u.raw loc,count+1),false)
  if status == 0 then return (.inr (.error (u.err "EOF")),false)
  if status != 200 then return (.inr (.error ("Received response code " ++ toString status)),false)
  let chunked := (header lines "transfer-encoding").toLower == "chunked"
  let packed := (header lines "content-encoding").toLower == "gzip"
  let body := if chunked then unchunk [] data data.length else
    data.take ((header lines "content-length").toNat?.getD data.length)
  return (.inr (.ok body), packed)

def step (skip : Bool) (c : Cursor) :=
  let u := Ws.Location.parse c.1
  chain (download u skip) fun resp =>
    let (val,packed) := match resp with
      | .error e => (Sum.inr (Except.error e),false)
      | .ok bs => parseResponse u c.2 bs
    PosixMachine.doneOr <| match val with
      | .inr (.ok body) => if packed then
          .inr <| (stream "/usr/bin/gzip" ["-dc"] body).map (fun r => Sum.inr (Except.ok (r.getD body)) : Option Bytes → Step)
        else .inl val
      | _ => .inl val

def fetch (url : String) (skip : Bool) := iterate (url,0) (step skip)

end Ws.Http
