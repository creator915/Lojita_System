import LojitaCtx.Posix.Types
namespace Eye.Screen

def esc := "\x1b["
def rep (n : Nat) (ch : Char := ' ') := String.ofList (List.replicate n ch)
def clip (s : String) (n : Nat) := (s.take n).toString
def pad (s : String) (n : Nat) := s ++ rep (n-s.length)

-- Palette indexes 0..15 and a grey RGB highlight. 16 denotes terminal default.
structure Ink where
  fg : Nat := 16
  bg : Nat := 16
  bold : Bool := false
  rev : Bool := false
  under : Bool := false
  deriving Inhabited, BEq

def fg (n : Nat) : Ink := {fg := n}
def bold (n : Nat) : Ink := {fg := n, bold := true}
def selectInk : Ink := {fg := 0, bg := 3}

structure Cell where
  c : Char := ' '
  ink : Ink := {}
  deriving Inhabited, BEq

structure Canvas where
  w : Nat
  h : Nat
  grid : Array Cell
  deriving Inhabited

def empty (w h : Nat) : Canvas := ⟨w,h,Array.replicate (w*h) {}⟩

abbrev Paint := StateM Canvas Unit

def charWidth (ch : Char) : Nat :=
  let n := ch.toNat
  if n < 32 || (127 ≤ n && n ≤ 159) || (768 ≤ n && n ≤ 879) || n == 8205 || n == 65039 then 0
  else if (n ≥ 4352 && n ≤ 4447) || (n ≥ 11904 && n ≤ 42191 && n != 12351) ||
          (n ≥ 44032 && n ≤ 55203) || (n ≥ 63744 && n ≤ 64255) ||
          (n ≥ 65281 && n ≤ 65376) || (n ≥ 127744 && n ≤ 129791) || n ≥ 131072 then 2
  else 1

def put (x y : Nat) (s : String) (ink : Ink := {}) (limit : Nat := 65535) : Paint :=
  modify fun ⟨w,h,grid⟩ => Id.run do
    if y ≥ h || x ≥ w then return ⟨w,h,grid⟩
    let mut g := grid
    let mut i := x
    for c in s.toList do
      let n := charWidth c
      if n == 0 then continue
      if i+n > min w (x+limit) then break
      g := g.set! (y*w+i) ⟨c,ink⟩
      if n == 2 then g := g.set! (y*w+i+1) {}
      i := i+n
    return ⟨w,h,g⟩

abbrev Spans := List (String × Ink)
def spanWidth (parts : Spans) : Nat := parts.foldl (fun n p => n+p.1.length) 0

def spans (x y : Nat) (parts : Spans) (limit : Nat := 65535) (skip : Nat := 0) : Paint := do
  let mut dx := 0
  for (s,style) in parts do
    let pos := dx-skip
    if pos < limit then put (x+pos) y (s.drop (skip-dx)).toString style (limit-pos)
    dx := dx+s.length

def center (x y w : Nat) (parts : Spans) : Paint :=
  let n := spanWidth parts
  spans (x+(w-n)/2) y parts w ((n-w)/2)

def box (x y w h : Nat) (ink : Ink := {}) (round := true) : Paint := do
  if w == 0 || h == 0 then return
  let line := rep (w-2) '─'
  put x y ((if round then "╭" else "┌") ++ line ++ if round then "╮" else "┐") ink w
  for dy in [1:h-1] do
    put x (y+dy) "│" ink
    put (x+w-1) (y+dy) "│" ink
  if h > 1 then put x (y+h-1) ((if round then "╰" else "└") ++ line ++ if round then "╯" else "┘") ink w

def color (bg : Bool) (n : Nat) : String :=
  if n == 16 then if bg then "49" else "39"
  else (if bg then "48;" else "38;") ++ (if n == 17 then "2;60;60;60" else "5;" ++ toString n)

def styleDiff (a b : Ink) (plain : Bool) : String :=
  (if a.rev && !b.rev then esc ++ "27m" else "") ++
  (if a.bold && !b.bold then esc ++ "22m" else "") ++
  (if a.under && !b.under then esc ++ "24m" else "") ++
  (if b.rev && !a.rev then esc ++ "7m" else "") ++
  (if b.bold && !a.bold then esc ++ "1m" else "") ++
  (if b.under && !a.under then esc ++ "4m" else "") ++
  (if a.fg != b.fg || a.bg != b.bg then
    esc ++ (if plain then ";" else color false b.fg ++ ";" ++ color true b.bg) ++ "m" else "")

-- Traverse changed cells in row order, suppressing redundant moves and attributes.
def diff (prev now : Canvas) (plain : Bool) : String := Id.run do
  let resize := now.w != prev.w || now.h != prev.h
  let mut s := if resize && prev.w != 0 then esc ++ "2J" else ""
  let mut ink : Ink := {}
  let mut last := now.grid.size
  let mut skip := 0
  for i in [:now.grid.size] do
    let cell := now.grid[i]!
    if i < skip then continue
    if charWidth cell.c == 2 then skip := i+2
    if cell == (if resize then {} else prev.grid[i]!) then continue
    if i%now.w == 0 || i != last+1 then
      s := s ++ esc ++ toString (i/now.w+1) ++ ";" ++ toString (i%now.w+1) ++ "H"
    if ink != cell.ink then
      s := s ++ styleDiff ink cell.ink plain
      ink := cell.ink
    s := s.push cell.c
    last := i
  return s ++ (if plain then "\x1b[m\x1b[m\x1b[m" else "\x1b[39m\x1b[49m\x1b[59m") ++ "\x1b[0m\x1b[?25l"

end Eye.Screen
