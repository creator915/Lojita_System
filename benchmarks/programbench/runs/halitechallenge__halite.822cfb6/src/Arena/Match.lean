import Arena.Types
import Arena.Terrain
import Arena.Wire
import Arena.Step
import Arena.Child
namespace Arena.Match
open Arena.Types Arena.Wire

structure Player where
  id : Nat
  name : String := ""
  channel : Child.Channel
  active : Bool := true
  waiting : Bool := false
  errored : Bool := false
  last : Int := -1
  tiles : Nat := 1
  totalTiles : Nat := 1
  log : List String := []
  deriving Inhabited

structure Game where
  cfg : Config
  seed : Nat
  stamp : String
  turn : Nat := 0
  board : Board
  players : Array Player
  transcript : String := ""
  frames : List String := []
  actions : List String := []
  moves : Moves := #[]
  deriving Inhabited

def note (g : Game) (s : String) : Game :=
  if g.cfg.quiet then g else {g with transcript := g.transcript ++ s ++ "\n"}

def start (cfg : Config) (seed : Nat) (stamp : String) (b : Board) (ps : Array Player) : Game :=
  { cfg, seed, stamp, board := b, players := ps
    frames := if cfg.noReplay then [] else [frame b] }

def lose (b : Board) (id : Nat) : Board :=
  {b with cells := b.cells.map fun c => if c.owner == id then {c with owner := 0} else c}

def accept (g : Game) (idx ms : Nat) (response : Option String) : Game := Id.run do
  let p := g.players[idx]!
  let id := toString p.id
  let m := if g.turn == 0 then some g.moves else
    response.bind (moves g.board p.id g.moves)
  let bad := m.isNone || response.isNone
  let log := logLine g.turn ms response (m.isNone && response.isSome)
    (if response.isNone then stringOf p.channel.pending else "") :: p.log
  let mut p := {p with log, waiting := false}
  let mut g := g
  if bad then
    if response.isSome then
      g := note g "Bot sent an invalid character - ejecting from game."
    else
      g := note g ("Bot #" ++ id ++ " timeout or error (Unix) 0")
    let name := if g.turn == 0 then "Bot #" ++ id ++ "; timed out during Init" else p.name
    p := {p with active := false, errored := true, name}
    g := {g with board := lose g.board p.id}
  else if g.turn == 0 then
    let name := stringOf ((bytes (response.getD "")).take 30)
    g := note g ("Init Message received from player " ++ id ++ ", " ++ name ++ ".")
    p := {p with last := 0, name}
  else
    g := {g with moves := m.getD g.moves}
  return {g with players := g.players.setIfInBounds idx p}

def measure (b : Board) (turn : Nat) (p : Player) : Player := Id.run do
  if !p.active then return p
  let mut tiles := 0
  for c in b.cells do
    if c.owner == p.id then
      tiles := tiles+1
  if tiles == 0 then return {p with active := false}
  return {p with tiles, totalTiles := p.totalTiles + tiles, last := turn}

def resolve (g : Game) : Game := Id.run do
  if g.turn == 0 then return g
  let b := if g.players.any (·.active) then Step.advance g.board g.moves else g.board
  let ps := g.players.map (measure b g.turn)
  let mut frames := g.frames
  let mut actions := g.actions
  if !g.cfg.noReplay then
    frames := frame b :: frames
    actions := moveFrame b g.moves :: actions
  return {g with players := ps, board := b, frames, actions}

def over (g : Game) : Bool :=
  if g.turn >= Terrain.turns g.board.w g.board.h then true
  else if g.players.size == 1 then g.turn > 0 && g.board.cells.all (·.owner == 1)
  else (g.players.filter (·.active)).size < 2

def label (g : Game) (p : Player) : String :=
  stringOf ((bytes (g.cfg.names[p.id-1]?.getD p.name)).take 30)

def better (a b : Player) : Bool :=
  if a.last != b.last then a.last > b.last
  else if a.tiles != b.tiles then a.tiles > b.tiles
  else if a.totalTiles != b.totalTiles then a.totalTiles > b.totalTiles
  else a.id > b.id

def logName (g : Game) (p : Player) : String := toString p.id ++ "-" ++ g.stamp ++ ".log"

def results (g : Game) (path : Option String) : String := Id.run do
  let mut r := g.transcript
  if let some file := path then
    let seed := toString g.seed
    if g.cfg.quiet then r := r ++ file ++ " " ++ seed ++ "\n"
    else r := r ++ "Map seed was " ++ seed ++ "\nOpening a file at " ++ file ++ "\n"
  for p in g.players do
    let rank := toString ((g.players.filter (fun q => better q p)).size+1)
    if g.cfg.quiet then
      r := r ++ toString p.id ++ " " ++ rank ++ " " ++ toString p.last ++ "\n"
    else
      r := r ++ "Player #" ++ toString p.id ++ ", " ++ label g p ++ ", came in rank #" ++ rank ++
        " and was last alive on frame #" ++ toString p.last ++ "!\n"
  if g.cfg.quiet then
    let errs := g.players.toList.filter (·.errored)
    r := r ++ String.intercalate " " (errs.map fun p => toString p.id) ++ " \n" ++
      String.intercalate " " (errs.map (logName g)) ++ " "
  return r

end Arena.Match
