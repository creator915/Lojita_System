import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.PosixFunctor
import Arena.Types
import Arena.Cli
import Arena.Sys
import Arena.Child
import Arena.Terrain
import Arena.Wire
import Arena.Match
namespace Arena.Main
open LojitaCtx.Posix LojitaCtx.Oracle Arena.Types Arena.Sys Arena.Match

inductive Phase where
  | begin
  | sendRound (g : Game)
  | collect (g : Game) (started : Nat)
  | endRound (g : Game)

abbrev Transition := Action (Sum Phase UInt32)

def beginMatch (cfg : Config) : Transition := do
  let now ← clock true
  let seed := cfg.seed.getD 0
  let seed := if seed == 0 then (now/1000)%4294967296 else seed
  let size := Arena.Terrain.defaultSize (now/1000000000)
  let (w,h) := cfg.dims.getD (0,0)
  let (w,h) := if w == 0 && h == 0 then (size,size) else (w.toNat,h.toNat)
  let count := cfg.bots.length
  let n := max count (cfg.count.getD 1).toNat
  let some b := Arena.Terrain.board w h n count seed
    | say (Arena.Cli.flushedLaunch cfg)
      return .inr 139
  say (Arena.Cli.announce cfg)
  let path ← Child.searchPath
  let mut ps : Array Player := #[]
  for command in cfg.bots do
    let channel ← Child.launch command path
    ps := ps.push {id := ps.size+1, channel}
  say (Arena.Wire.dimensions b ++ "\n")
  return .inl (.sendRound (start cfg seed (toString (now/1000000000)) b ps))

def boot : Transition := do
  match Arena.Cli.parse (← args) with
  | .ok cfg => beginMatch cfg
  | .error e =>
    say e.out
    send 2 e.err
    return .inr e.code

def sendRound (g : Game) : Transition := do
  let init := g.turn == 0
  let mut g := if init then g else note g ("Turn " ++ toString g.turn)
  let body := if !(g.players.any (·.active)) then ""
              else if init then Arena.Wire.hello g.board else Arena.Wire.stateLine g.board
  let buf := body.toUTF8
  let mut ps := #[]
  let started ← clock
  for p in g.players do
    if p.active then
      let id := toString p.id
      let msg := if init then (id ++ "\n").toUTF8 ++ buf else buf
      let ch ← Child.post p.channel msg
      if init then g := note g ("Init Message sent to player " ++ id ++ ".")
      ps := ps.push {p with channel := ch, waiting := true}
    else ps := ps.push p
  g := {g with players := ps, moves := Array.replicate (g.board.w*g.board.h) 0}
  return .inl (.collect g started)

def update (g : Game) (idx : Nat) (ch : Child.Channel) : Game :=
  {g with players := g.players.modify idx (fun p => {p with channel := ch})}

-- Poll all outstanding streams against the same deadline. When one
-- bot disconnects, collect the other responses before adjudicating it.
def collect (state : Game) (started : Nat) : Transition := do
  let elapsed := ((← clock) - started) / 1000000
  let limit := if state.turn == 0 then 30000 else 1500
  let timeout := if state.cfg.noTimeout then none else some (limit-elapsed)
  let mut g := state
  let mut reqs := []
  for p in state.players do
    if p.waiting then
      let i := p.id-1
      if let some (line,ch) := Child.popLine p.channel then
        g := accept (update g i ch) i elapsed (some line)
      else if timeout == some 0 || p.channel.pending.length > 16777216 then
        g := accept g i elapsed none
      else
        reqs := reqs ++ Child.requests p.channel
  if !g.players.any (·.waiting) then return .inl (.endRound g)
  let result : Ret (List Nat) ← FreeSys.call (PolyOp.await (.poll reqs timeout false)).toSys hIo
  if let .ok masks := result then
    let mut remaining := masks
    let ps := g.players
    for p in ps do
      if p.waiting && !p.channel.eof then
        let n := (Child.requests p.channel).length
        let ch ← Child.service p.channel (remaining.take n)
        remaining := remaining.drop n
        g := update g (p.id-1) ch
  return .inl (.collect g started)

def writeReplay (g : Game) : Action (Option String) := do
  let dir := if g.cfg.dir.endsWith "/" then g.cfg.dir else g.cfg.dir ++ "/"
  let file := g.stamp ++ "-" ++ toString g.seed ++ ".hlt"
  let data := Arena.Wire.replay g.board (g.players.toList.map (label g)) g.frames.reverse g.actions.reverse
  for path in [dir ++ "Replays/" ++ file, dir ++ file] do
    if ← fileOut path data then return some path
  return none

def finish (g : Game) : Transition := do
  for p in g.players do Child.finish p.channel
  let path ← if g.cfg.noReplay then pure none else writeReplay g
  if !g.cfg.noReplay && path.isNone then
    let transcript := bytes g.transcript
    send 1 (stringOf (transcript.take (transcript.length / 4096 * 4096)))
    send 2 "terminate called after throwing an instance of 'std::runtime_error'\n  what():  Could not open file for replay\n"
    return .inr 134
  for p in g.players do
    if p.errored then
      let _ ← fileOut (logName g p) (String.join p.log.reverse)
  say (results g path)
  return .inr 0

def step : Phase → Transition
  | .begin => boot
  | .sendRound g => sendRound g
  | .collect g started => collect g started
  | .endRound g =>
    let g := resolve g
    if over g then finish g
    else pure (.inl (.sendRound {g with turn := g.turn+1}))

def app : PosixMachine CoreCaps Phase UInt32 := ⟨.begin, step⟩

end Arena.Main
