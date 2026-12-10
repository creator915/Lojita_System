import Pastel.Core
import Pastel.Args
import Pastel.PickTool
import Pastel.Runtime
import Pastel.Panels
import Pastel.View
namespace Pastel.Commands
open Pastel.Core Pastel.Args Pastel.Runtime Pastel.View

inductive Feed where
  | args (tail : List String)
  | pipe

inductive Destination where
  | item (next : Feed) (rev : List Color)
  | mixWith (other : Color) (next : Feed)
  | paintFg
  | morePicks (remaining : Nat)

inductive Phase where
  | finish (o : Output)
  | start
  | consume (feed : Feed) (rev : List Color)
  | resolve (s : String) (after : Destination)
  | accept (c : Color) (after : Destination)
  | paint (c : Option Color)
  | invokePick (after : Destination)
  | doPicks (count : Nat)
  | randomBatch (left seed : Nat)
  | gradientBatch (stops : Array Color) (total pos : Nat)

def invalidNum (s : String) := fatal ("Could not parse number '" ++ s ++ "'")
def invalidColor (s : String) := fatal ("Could not parse color '" ++ s ++ "'")

def floatArg (s : String) : Option Float :=
  match s.toLower with
  | "nan" | "+nan" | "-nan" => some (0/0)
  | "inf" | "+inf" | "infinity" | "+infinity" => some (1/0)
  | "-inf" | "-infinity" => some (-1/0)
  | _ => number s

def countArg (s : String) : Option Nat := do
  let n ← (if s.startsWith "+" then (s.drop 1).toString else s).toNat?
  if n < 2^64 then some n else none

def parsed (b : Backend) (s : String) (after : Destination) : Phase :=
  match b.parse s with
  | some c => .accept c after
  | none => .finish (invalidColor s)

def feedFor (ss : List String) : Feed := if ss.isEmpty then .pipe else .args ss
def output (s : String) : Output := { out := s }

def allColors (cfg : Config) : Bool := ["gradient","distinct","sort-by"].contains cfg.cmd

def initial (b : Backend) (cfg : Config) (ctx : Context) : Action Phase :=
  let p := cfg.pos
  let render := display b cfg ctx
  match cfg.cmd with
  | "paint" =>
    let raw := p.headD ""
    .again (if raw == "default" then .paint none else .resolve raw .paintFg)
  | "colorcheck" => .finish (output Pastel.Panels.colorcheck)
  | "list" =>
    let names := b.listNames (cfg.get "sort" "hue") ctx.seed
    let s := if ctx.outTTY then String.join (names.map fun n =>
      match b.parse n with
      | some c => styled b (colorMode cfg ctx) none (some c) [] "      " ++ "  " ++ n ++ "\n"
      | none => n ++ "\n") else String.join (names.map (· ++ "\n"))
    .finish (output s)
  | "random" =>
    let ns := cfg.get "number" "10"
    match countArg ns with
    | none => .finish (invalidNum ns)
    | some n => .again (.randomBatch n ctx.seed)
  | "gray" =>
    let s := p.headD ""
    match floatArg s with | none => .finish (invalidNum s) | some n => .finish (output (render (b.gray n)))
  | "pick" =>
    let ns := p.headD "1"
    match countArg ns with
    | none => .finish (invalidNum ns)
    | some n => .send {err := pickerSpectrum b cfg ctx} (.doPicks n)
  | "distinct" =>
    let ns := p.headD "10"
    match countArg ns with
    | none => .finish (invalidNum ns)
    | some n =>
      if n < 2 then .finish (fatal "The number of colors must be larger than one")
      else .again (.consume (.args (p.drop 1)) [])
  | "gradient" =>
    let ns := cfg.get "number" "10"
    match countArg ns with
    | none => .finish (invalidNum ns)
    | some n =>
      if n < 2 then .finish (fatal "The specified color count must be larger than one")
      else if p.length < 2 then .finish (fatal "The number of color arguments must be larger than one")
      else .again (.consume (.args p) [])
  | _ =>
    let n := if cfg.cmd == "set" then 2 else
      if ["format","mix","sort-by","colorblind","lighten","darken","saturate","desaturate","rotate"].contains cfg.cmd then 1 else 0
    let colors := p.drop n
    if colors.isEmpty && ctx.inTTY then .finish (fatal "No color arguments supplied")
    else .again (.consume (feedFor colors) [])

def endFeed (b : Backend) (cfg : Config) (ctx : Context) (rev : List Color) : Phase :=
  let render := display b cfg ctx
  let emit (cs : List Color) := output (String.join (cs.map render))
  match cfg.cmd with
  | "gradient" =>
    .gradientBatch rev.reverse.toArray ((countArg (cfg.get "number" "10")).getD 10) 0
  | "sort-by" => .finish (emit (sortColors b cfg ctx rev.reverse))
  | "distinct" =>
    let n := (countArg (cfg.pos.headD "10")).getD 10
    if rev.length > n then .finish (fatal "The number of fixed colors must be smaller than the total number of colors")
    else
      let (cs,msg) := b.distinctColors (cfg.get "metric" "CIE76") n ctx.seed rev.reverse (cfg.flag "verbose")
      .finish {emit cs with err := msg}
  | _ => .finish {}

def onItem (b : Backend) (cfg : Config) (ctx : Context) (c : Color) (rest : Feed) (rev : List Color) : Action Phase :=
  let next := Phase.consume rest []
  let render (x : Color) := Action.send (output (display b cfg ctx x)) next
  let arg := cfg.pos.headD ""
  if allColors cfg then .again (.consume rest (c::rev)) else
  match cfg.cmd with
  | "format" => .send (output (formatted b (colorMode cfg ctx) (cfg.pos.headD "hex") c)) next
  | "color" => render c
  | "mix" => .again (.resolve arg (.mixWith c rest))
  | "lighten" | "darken" | "saturate" | "desaturate" | "rotate" | "set" =>
    let s := if cfg.cmd == "set" then (cfg.pos[1]?).getD "" else arg
    match floatArg s with
    | none => .finish (invalidNum s)
    | some n => render (b.change cfg.cmd arg n c)
  | _ => render (b.change cfg.cmd arg 0 c)

def step (b : Backend) (cfg : Config) (ctx : Context) : Phase → Action Phase
  | .finish o => .finish o
  | .start => initial b cfg ctx
  | .consume (.args []) rev => .again (endFeed b cfg ctx rev)
  | .consume (.args (s :: ss)) rev => .again (.resolve s (.item (.args ss) rev))
  | .consume .pipe rev => .readOne fun
    | none => endFeed b cfg ctx rev
    | some s => parsed b (trimInput s) (.item .pipe rev)
  | .resolve s after =>
    if s == "-" then .readOne fun
      | none => .finish (fatal "Could not read color from standard input")
      | some line => parsed b (trimInput line) after
    else if s == "pick" then .send {err := pickerSpectrum b cfg ctx} (.invokePick after)
    else .again (parsed b s after)
  | .invokePick after => .pick (Pastel.PickTool.candidates ctx.env cfg.picker) fun
    | none => .finish Pastel.Panels.missingPicker
    | some s => parsed b s after
  | .randomBatch left seed =>
    if left == 0 then .finish {} else
      let size := min 64 left
      let (cs, seed') := b.randomBatch (cfg.get "strategy" "vivid") size seed
      .send (output (String.join (cs.map (display b cfg ctx)))) (.randomBatch (left-size) seed')
  | .gradientBatch stops total pos =>
    if pos >= total then .finish {} else
      let size := min 64 (total-pos)
      let cs := b.gradient (cfg.get "colorspace" "Lab") stops total pos size
      .send (output (String.join (cs.map (display b cfg ctx)))) (.gradientBatch stops total (pos+size))
  | .doPicks 0 => .finish {}
  | .doPicks (n+1) => .again (.invokePick (.morePicks n))
  | .accept c (.morePicks n) => .send (output (display b cfg ctx c)) (.doPicks n)
  | .accept c (.item rest rev) => onItem b cfg ctx c rest rev
  | .accept base (.mixWith other rest) =>
    let sf := cfg.get "fraction" "0.5"
    match floatArg sf with
    | none => .finish (invalidNum sf)
    | some f => .send (output (display b cfg ctx (b.mix (cfg.get "colorspace" "Lab") base other f))) (.consume rest [])
  | .accept c .paintFg => .again (.paint (some c))
  | .paint fg =>
    let bg := cfg.opts.lookup "on"
    let color := bg.bind b.parse
    if bg.isSome && color.isNone then .finish (invalidColor (bg.getD "")) else
    let put (s : String) := output (paintText b cfg (colorMode cfg ctx) fg color s)
    match cfg.pos.drop 1 with
    | [] => .readBody (fun s => .finish (put s))
    | ss => .finish (put (String.intercalate " " ss))

end Pastel.Commands
