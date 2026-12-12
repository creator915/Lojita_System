import Arena.Types
namespace Arena.Wire
open Arena.Types

def dimensions (b : Board) : String := toString b.w ++ " " ++ toString b.h

def stateLine (b : Board) : String := Id.run do
  let mut out := ""
  let mut owner := 0
  let mut run := 0
  for c in b.cells do
    if owner != c.owner then
      if run != 0 then out := out ++ toString run ++ " " ++ toString owner ++ " "
      owner := c.owner
      run := 0
    run := run+1
  out := out ++ toString run ++ " " ++ toString owner ++ " "
  for c in b.cells do out := out ++ toString c.strength ++ " "
  return out.push '\n'

def hello (b : Board) : String := Id.run do
  let mut out := dimensions b ++ " \n"
  for c in b.cells do out := out ++ toString c.production ++ " "
  return out ++ "\n" ++ stateLine b

def moves (b : Board) (id : Nat) (m : Moves) (s : String) : Option Moves := Id.run do
  if s.toList.any (fun c => !c.isDigit && c != ' ') then return none
  let mut a := m
  let mut x := 0
  let mut y := 0
  let mut field := 0
  let mut digits := false
  let mut n := 0
  for c in s.toList ++ [' '] do
    if c.isDigit then
      n := min 4294967295 (n*10+c.toNat-48)
      digits := true
    else if digits then
      if field == 0 then x := n
      else if field == 1 then y := n
      else
        if x >= b.w || y >= b.h then return some a
        let i := y*b.w + x
        if b.cells[i]!.owner == id then a := a.setIfInBounds i (n%256)
      digits := false
      field := (field+1)%3
      n := 0
  return some a

def hex (n : Nat) : Char := Char.ofNat (if n < 10 then n+48 else n+87)

def quoted (s : String) : String := Id.run do
  let mut r := "\""
  for c in s.toList do
    match c with
    | '"' => r := r ++ "\\\""
    | '\\' => r := r ++ "\\\\"
    | '\n' => r := r ++ "\\n"
    | '\t' => r := r ++ "\\t"
    | '\r' => r := r ++ "\\r"
    | _ =>
      if c.toNat == 8 then r := r ++ "\\b"
      else if c.toNat == 12 then r := r ++ "\\f"
      else if c.toNat < 32 then r := ((r ++ "\\u00").push (hex (c.toNat/16))).push (hex (c.toNat%16))
      else r := r.push c
  return r.push '"'

def matrix (w h : Nat) (val : Nat → String) : String := Id.run do
  let mut r := "["
  for y in [:h] do
    if y != 0 then r := r.push ','
    r := r.push '['
    for x in [:w] do
      if x != 0 then r := r.push ','
      r := r ++ val (y*w+x)
    r := r.push ']'
  return r.push ']'

def frame (b : Board) : String :=
  matrix b.w b.h fun i =>
    let c := b.cells[i]!
    "[" ++ toString c.owner ++ "," ++ toString c.strength ++ "]"

def moveFrame (b : Board) (m : Moves) : String :=
  matrix b.w b.h (fun i => toString m[i]!)

def replay (b : Board) (names : List String) (frames actions : List String) : String :=
  "{\"frames\":[" ++ String.intercalate "," frames ++
  "],\"height\":" ++ toString b.h ++ ",\"moves\":[" ++ String.intercalate "," actions ++
  "],\"num_frames\":" ++ toString frames.length ++ ",\"num_players\":" ++ toString names.length ++
  ",\"player_names\":[" ++ String.intercalate "," (names.map quoted) ++
  "],\"productions\":" ++ matrix b.w b.h (fun i => toString b.cells[i]!.production) ++
  ",\"version\":11,\"width\":" ++ toString b.w ++ "}"

def logLine (turn ms : Nat) (line : Option String) (invalid : Bool) (fragment : String) : String :=
  let tag := if turn == 0 then " --- Init ---\n" else
    "-----------------------------------------------------------------------------\n --- Frame #" ++ toString turn ++ " ---\n"
  match line with
  | none => tag ++ "\nERRORED!\n" ++
    (if fragment.isEmpty then "No response received." else "Response received (if any):\n" ++ fragment)
  | some s =>
    tag ++ s ++ "\n --- Bot used " ++ toString ms ++ " milliseconds ---\n" ++
    (if invalid then "ERRORED!\nResponse received (if any):\n" ++ s else "")

end Arena.Wire
