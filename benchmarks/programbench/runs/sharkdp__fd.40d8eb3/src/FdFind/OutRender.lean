import FdFind.Types
import FdFind.OutTemplate
import FdFind.OutColor
import LojitaCtx.Posix.Types
namespace FdFind.OutRender

open FdFind.Types FdFind.OutColor FdFind.OutTemplate LojitaCtx.Posix

def useColor (cfg : Config) (rt : RunEnv) : Bool :=
  if cfg.color == "always" then true else if cfg.color == "never" then false else
    rt.tty && ((rt.var "NO_COLOR").getD "").isEmpty

def useLink (cfg : Config) (rt : RunEnv) : Bool :=
  cfg.hyperlink == "always" || (cfg.hyperlink == "auto" && useColor cfg rt)

private def hex (n : Nat) : Char := Char.ofNat (if n < 10 then 48+n else 55+n)

private def uriByte (acc : String) (byte : UInt8) : String :=
  let n := byte.toNat
  if (n >= 65 && n <= 90 || n >= 97 && n <= 122 || n >= 48 && n <= 57 ||
      "-._~/!$&'()*+,;=:@".contains (Char.ofNat n)) then acc.push (Char.ofNat n)
  else ((acc.push '%').push (hex (n / 16))).push (hex (n % 16))

def fileLink (host absPath label : String) : String :=
  "\x1b]8;;file://" ++ host ++ (bytes absPath).foldl uriByte "" ++ "\x1b\\" ++ label ++ "\x1b]8;;\x1b\\"

structure Renderer where
  fmt : Option Template
  colors : Option Palette
  host : Option String
  sep : String
  delim : String

def renderer (cfg : Config) (rt : RunEnv) : Renderer :=
  { fmt := cfg.format.map parse
    colors := if useColor cfg rt then some (palette rt) else none
    host := if useLink cfg rt then some rt.hostname else none
    sep := cfg.separator
    delim := if cfg.print0 then "\x00" else "\n" }

private def painted (p : Palette) (sep : String) (e : Entry) : String :=
  let pref := (e.path.dropEnd e.name.length).toString
  let parentStyle := p.style "di"
  let head := paint parentStyle (withSep sep pref)
  let sty := p.entryStyle e
  head ++ paint sty e.name ++ (if e.stat.kind == .directory then paint parentStyle sep else "")

/-- One complete record, including the terminator (which is never styled or linked). -/
def Renderer.record (r : Renderer) (e : Entry) : String :=
  match r.fmt with
  | some t => expand (views r.sep e) t ++ r.delim
  | none =>
    let label := match r.colors with
      | some p => painted p r.sep e
      | none => withSep r.sep e.path ++ (if e.stat.kind == .directory then r.sep else "")
    let out := match r.host with
      | none => label
      | some h => fileLink h e.absPath label
    out ++ r.delim

end FdFind.OutRender
