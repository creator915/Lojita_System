import Spin.Types
import Spin.Ansi
import Spin.Json
import Spin.Net
import Spin.Lex
import Spin.Words
import Spin.ThemeRegex
namespace Spin.Highlight
open Spin.Types

private def flush (a : Run) : List String → Run
  | [] => a
  | ss => .plain (String.join ss.reverse) :: a

def coalesce (r : Run) : Run := Id.run do
  let mut out := []
  let mut raw := []
  for p in r do
    match p with
    | .plain s => raw := s :: raw
    | .atom "" s =>
      if !s.contains '\x1b' then raw := s :: raw else
        out := p :: flush out raw
        raw := []
    | _ =>
      out := p :: flush out raw
      raw := []
  return (flush out raw).reverse

def colorLine (o : Options) (rules : Spin.ThemeRegex.Rules) (s : String) : String :=
  let group := fun (name : String) (f : Options → Run → Run) (r : Run) =>
    if o.on name then
      let res := f o r
      if o.styles.isEmpty then res else coalesce res
    else r
  let r := Spin.Ansi.runs s
  let r := if o.on "json" then
    plainMap Spin.Ansi.runs (coalesce (plainMap (fun raw => (Spin.Json.parseLine o raw).getD [.plain raw]) r))
    else r
  let r := Spin.ThemeRegex.applyPrepared rules r
  let r := group "dates" Spin.Lex.dates r
  let r := group "ip-addresses" Spin.Net.ips r
  let r := group "key-value-pairs" Spin.Words.keys r
  let r := group "urls" Spin.Net.urls r
  let r := group "paths" Spin.Net.paths r
  let r := group "uuids" Spin.Lex.uuids r
  let r := group "pointers" Spin.Lex.pointers r
  let r := group "processes" Spin.Net.processes r
  let r := group "numbers" Spin.Lex.numbers r
  let r := Spin.Words.keywords o r
  render (group "quotes" Spin.Words.quotes r)

def line (o : Options) : String → String :=
  colorLine o ((Spin.ThemeRegex.prepare o).toOption.getD [])

end Spin.Highlight
