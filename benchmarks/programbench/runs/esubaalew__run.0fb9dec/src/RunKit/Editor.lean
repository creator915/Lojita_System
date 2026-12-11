import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Syscall
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace RunKit.Editor
open LojitaCtx.Posix LojitaCtx.Io

def fdCap : .fdIoCap ∈ CoreCaps := .head _
def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def ttyCap : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def bytes (s : String) : Bytes := s.toUTF8.data.toList
def path := bytes ".run_history"

-- Newest first. Avoid rewriting untouched or empty history files on EOF.
structure History where
  lines : List String := []
  dirty : Bool := false
  deriving Inhabited

def add (h : History) (line : String) : History :=
  if line.isEmpty || h.lines.head? == some line then h
  else ⟨line :: h.lines.take 99, true⟩

def record (h : History) (line : String) : History :=
  let trimmed := line.trimAscii.toString
  add h (if trimmed.startsWith ":" then trimmed else line.trimAsciiEnd.toString)

def unquote : List Char → List Char
  | '\\' :: 'n' :: xs => '\n' :: unquote xs
  | '\\' :: '\\' :: xs => '\\' :: unquote xs
  | x :: xs => x :: unquote xs
  | [] => []

def decodeHistory (s : String) : History :=
  let ls := (s.replace "\r\n" "\n").splitOn "\n"
  let ls := if ls.head? == some "#V2" then ls.drop 1 |>.map fun l => String.ofList (unquote l.toList)
            else ls
  let h := ls.foldl add {}
  { h with dirty := false }

def encodeHistory (h : History) : String :=
  "#V2\n" ++ String.join (h.lines.reverse.map fun s =>
    ((s.replace "\\" "\\\\").replace "\n" "\\n") ++ "\n")

def loadHistory :=
  (FsLib.readFileAll fdCap fsCap path).map fun
    | .ok bs => decodeHistory ((String.fromUTF8? bs.toByteArray).getD "")
    | _ => {}

def saveHistory (h : History) : PosixMachine CoreCaps FsLib.AtomicState Unit :=
  if h.dirty then
    (FsLib.writeFileAtomic fdCap fsCap path (bytes (encodeHistory h)) 0o600).map fun _ => ()
  else ⟨.finish (.ok ()), fun _ => pure (.inr ())⟩

def esc := "\x1b["
def gray := "192;197;206"
def orange := "208;135;112"
def violet := "180;142;173"
def cyan := "150;181;180"
def blue := "143;161;179"
def red := "191;97;106"
def green := "163;190;140"
def comment := "101;115;126"
def paint (color token : String) := esc ++ "38;2;" ++ color ++ "m" ++ token

def inWords (s words : String) : Bool := (words.splitOn " ").contains s

def wordColor (s prev : String) (call js params : Bool) : String :=
  if js then
    if inWords s "true false null undefined NaN Infinity" then orange
    else if inWords s "if else for while switch case return var const let function throw new class import export from async await" then violet
    else if call then cyan else if prev == "." then gray else red
  else if inWords s "True False None Ellipsis NotImplemented" then orange
  else if s == "print" && !call then violet
  else if inWords s "as assert async await break class continue def del elif else except finally for from global if import lambda nonlocal pass raise return try while with yield" then violet
  else if params then red
  else if inWords s "abs all any ascii bin callable chr compile delattr dir divmod enumerate eval exec filter format getattr globals hasattr hash help hex id input isinstance issubclass iter len locals map max min next oct open ord pow print range repr reversed round setattr sorted sum type vars zip" then cyan
  else if call || prev == "def" then blue
  else gray

def ident (c : Char) : Bool := c.isAlphanum || c == '_' || c.toNat ≥ 128


private def variableChar (c : Char) := ident c || "?#@$*!-".toList.contains c

-- Shell and Perl syntax use long runs for ordinary (unscoped) text:
-- e.g. the spaces and both arguments of echo are one grey range.
private def scriptColors (line : String) (perl : Bool) : String := Id.run do
  let mut todo := line.toList
  let mut out := ""
  let mut verb := true
  let mut value := false
  let mut quoted := none
  let mut isVar := false
  let mut arithmetic := false
  let mut chunk := ""
  let mut base := gray
  for _ in [:line.length] do
    let c :: cs := todo | break
    let mut group := [c]
    let mut col := gray
    let mut plain := false
    let prevBase := base
    if isVar then
      if ident c then group := c :: cs.takeWhile ident
      col := red
      isVar := false
    else if c == '$' && quoted != some '\'' && cs.head?.any variableChar then
      isVar := true
    else if !perl && c == '$' && cs.head? == some '(' then pure ()
    else if let some q := quoted then
      if c == q then
        quoted := none
        base := if value then green else gray
      else if perl && c == '\\' && !cs.isEmpty then
        col := cyan
        group := c :: cs.take 1
      else plain := true
    else if c == '\'' || c == '"' then
      quoted := some c
      base := green
    else if c == '#' then
      out := out ++ (if chunk.isEmpty then "" else paint base chunk) ++ paint comment "#"
      chunk := ""
      if !cs.isEmpty then out := out ++ paint comment (String.ofList cs)
      break
    else if perl then
      if verb && ident c then
        group := c :: cs.takeWhile ident
        let name := String.ofList group
        if inWords name "print printf m s split length join chomp die warn" then col := cyan
        else if inWords name "use my our local sub if else for while return" then col := violet
        else plain := true
        verb := false
      else plain := true
    else if c == '(' && cs.head? == some '(' then
      group := [c,c]
      arithmetic := true
      col := base
    else if c == ')' && cs.head? == some ')' then
      group := [c,c]
      arithmetic := false
      col := base
    else if arithmetic then
      if c.isDigit then
        group := c :: cs.takeWhile Char.isDigit
        col := orange
    else if c == ';' || c == '|' || c == '&' then
      if cs.head? == some c then group := [c,c]
      verb := true
      value := false
      base := gray
    else if c == '>' || c == '<' then pure ()
    else if verb && c.isWhitespace then group := c :: cs.takeWhile Char.isWhitespace
    else if verb && ident c then
      group := c :: cs.takeWhile (fun x => ident x || x == '-' || x == '/')
      let word := String.ofList group
      if (todo.drop group.length).head? == some '=' then
        col := red
        value := true
      else if inWords word "export local declare readonly unset if then else fi for while do done function" then
        col := violet
      else if inWords word "echo cd pwd printf read set alias type exit shift source eval exec test return" then
        col := cyan
      else col := blue
      verb := col == violet
    else if value && c == '=' then base := green
    else plain := true
    let token := String.ofList group
    if plain then chunk := chunk ++ token
    else
      if !chunk.isEmpty then out := out ++ paint prevBase chunk
      out := out ++ paint col token
      chunk := ""
    todo := todo.drop group.length
  if !chunk.isEmpty then out := out ++ paint base chunk
  return out ++ esc ++ "0m"

-- Token boundaries matter even between adjacent ranges of the same colour.
def highlight (prompt line : String) : String := Id.run do
  if line.isEmpty || line.trimAsciiStart.startsWith ":" then return line
  if prompt.startsWith "bash>" || prompt.startsWith "perl>" then
    return scriptColors line (prompt.startsWith "perl>")
  if prompt.startsWith "php>" && !line.startsWith "<?" then return paint gray line ++ esc ++ "0m"
  let rust := prompt.startsWith "rust>"
  let cLike := prompt.startsWith "c>" || prompt.startsWith "cpp>"
  let ruby := prompt.startsWith "ruby>"
  let js := prompt.startsWith "javascript" || prompt.startsWith "typescript"
  let mut todo := line.toList
  let mut prev := ""
  let mut quoteChar := none
  let mut out := ""
  let mut params := false
  let mut defining := false
  let mut forLoop := false
  let mut brackets := 0
  let mut formatQuote := false
  let mut broken := none
  for _ in [:line.length] do
    let c :: cs := todo | break
    let mut token := [c]
    let mut color := gray
    if let some q := quoteChar then
      if c == q then
        quoteChar := none
        formatQuote := false
      else if c == '{' && formatQuote then
        broken := quoteChar
        quoteChar := none
      else if c == '\\' then
        token := c :: cs.take 1
        color := cyan
      else
        token := c :: cs.takeWhile (fun a => a != q && a != '\\' && !(formatQuote && a == '{'))
        color := green
    else if c == '}' && broken.isSome then
      quoteChar := broken
      broken := none
    else if c == '"' || c == '\'' then
      formatQuote := ["f","F","rf","fr"].contains prev
      quoteChar := some c
    else if c == ',' && brackets == 0 then
      token := c :: cs.takeWhile Char.isWhitespace
    else if c == '#' && !js || js && c == '/' && cs.head? == some '/' then
      let delim := if js then "//" else "#"
      let rest := String.ofList (todo.drop delim.length)
      out := out ++ paint comment delim
      if !rest.isEmpty then out := out ++ paint comment rest
      break
    else if c.isDigit then
      token := c :: cs.takeWhile Char.isDigit
      color := orange
    else if c == '.' && prev.toNat?.isSome then color := orange
    else if ident c then
      let tail := cs.takeWhile ident
      token := c :: tail
      let s := String.ofList token
      let call := ((cs.drop tail.length).dropWhile Char.isWhitespace).head? == some '('
      let ends := cs.drop tail.length
      let suffix := String.ofList ends
      if js && s == "console" && suffix.startsWith "." && suffix.contains "(" then color := gray
      else if js && s == "Math" then color := "235;203;139"
      else if js && call && prev == "." && !line.contains "console." then color := blue
      else if ruby && inWords s "puts print p require" then color := cyan
      else if rust && suffix.startsWith "!(" then token := token ++ ['!']
      else if rust || cLike then
        if inWords s "int float char long double void auto bool const return if else for while fn let mut use pub" then color := violet
        else if call then color := if cLike && !suffix.contains ")" then cyan else blue
      else if s == "in" && forLoop then color := violet
      else if !js && inWords s "f F b B r R u U rf fr" && (suffix.startsWith "\"" || suffix.startsWith "'") then color := violet
      else if !js && s.length ≥ 2 && s.toList.all Char.isUpper then color := red
      else if !js && (s.endsWith "Error" || s == "Exception") then color := gray
      else color := wordColor s prev call js params
      if s == "for" then forLoop := true
      if s == "def" then defining := true
    else if c.isWhitespace then
      token := c :: cs.takeWhile Char.isWhitespace
    else if "!=<>+-*/%".toList.contains c && cs.head? == some '=' then
      token := [c,'=']
    else if c == '(' && defining then params := true
    else if c == ')' then
      defining := false
      params := false
    if quoteChar.isNone then
      if "([{".toList.contains c then brackets := brackets + 1
      else if ")]}".toList.contains c then
        if brackets == 0 && !js && !rust && !cLike then color := "43;48;59"
        brackets := brackets - 1
    let s := String.ofList token
    if !c.isWhitespace then prev := s
    out := out ++ paint color s
    todo := todo.drop token.length
  return out ++ esc ++ "0m"

structure Buffer where
  line : String := ""
  pos : Nat := 0
  index : Nat := 0
  draft : String := ""
  killed : String := ""
  seq : String := ""
  paste : Option String := none
  deriving Inhabited

def Buffer.left (b : Buffer) := b.line.toList.take b.pos
def Buffer.right (b : Buffer) := b.line.toList.drop b.pos

def put (b : Buffer) (s : String) : Buffer :=
  { b with line := String.ofList b.left ++ s ++ String.ofList b.right, pos := b.pos + s.length }

def navigate (h : History) (b : Buffer) (n : Nat) : Buffer :=
  let draft := if b.index == 0 then b.line else b.draft
  if n > h.lines.length then b else
  let s := if n == 0 then draft else h.lines[n-1]?.getD ""
  { b with index := n, line := s, pos := s.length, draft }

def removeRange (b : Buffer) (start stop : Nat) (kill := false) : Buffer :=
  let cs := b.line.toList
  let killed := if kill then String.ofList ((cs.drop start).take (stop-start)) else b.killed
  { b with pos := start, line := String.ofList (cs.take start ++ cs.drop stop), killed }

def wordSpan (l : List Char) : Nat :=
  let rest := l.dropWhile Char.isWhitespace
  l.length - (rest.dropWhile (!·.isWhitespace)).length

def edit (h : History) (b : Buffer) (k : String) : Buffer :=
  let n := b.line.length
  let i := b.pos
  match k with
  | "\x1b[A" | "\x1bOA" | "\x10" => navigate h b (b.index+1)
  | "\x1b[B" | "\x1bOB" | "\x0e" => if b.index > 0 then navigate h b (b.index-1) else b
  | "\x1b[C" | "\x1bOC" | "\x06" => { b with pos := min n (i+1) }
  | "\x1b[D" | "\x1bOD" | "\x02" => { b with pos := i-1 }
  | "\x1b[1;5D" | "\x1bb" => { b with pos := i - wordSpan b.left.reverse }
  | "\x1b[1;5C" | "\x1bf" => { b with pos := i + wordSpan b.right }
  | "\x1b[H" | "\x1bOH" | "\x1b[1~" | "\x1b[7~" | "\x01" => { b with pos := 0 }
  | "\x1b[F" | "\x1bOF" | "\x1b[4~" | "\x1b[8~" | "\x05" => { b with pos := n }
  | "\x04" | "\x1b[3~" => removeRange b i (i+1)
  | "\x7f" | "\x08" => removeRange b (i-1) i
  | "\x15" => removeRange b 0 i true
  | "\x0b" => removeRange b i n true
  | "\x17" | "\x1b\x7f" => removeRange b (i - wordSpan b.left.reverse) i true
  | "\x19" => put b b.killed
  | _ => if k.length == 1 && (k.toList.head?.getD ' ').toNat >= 32 then put b k else b

def cellWidth (c : Char) : Nat :=
  let n := c.toNat
  if 0x300 ≤ n && n ≤ 0x36f then 0
  else if (0x2e80 ≤ n && n ≤ 0xa4cf) || (0xac00 ≤ n && n ≤ 0xd7a3) ||
          (0xff01 ≤ n && n ≤ 0xff60) || (0x1f300 ≤ n && n ≤ 0x1faff) then 2
  else 1

def location (cols : Nat) (s : String) : Nat × Nat :=
  s.toList.foldl (fun (r,c) ch =>
    if ch == '\n' then (r+1,0)
    else
      let x := if ch == '\t' then c+8-c%8 else c+cellWidth ch
      (r+x/cols,x%cols)) (0,0)

def move (n : Nat) (dir : String) (short := false) : String :=
  if n == 0 then "" else esc ++ (if n == 1 && short then "" else toString n) ++ dir

def redraw (colored : Bool) (prompt : String) (cols : Nat) (old b : Buffer) : String :=
  let (r,_) := location cols (prompt ++ String.ofList old.left)
  let (bottom,_) := location cols (prompt ++ old.line)
  let (endRow,endCol) := location cols (prompt ++ b.line)
  let (row,col) := location cols (prompt ++ String.ofList b.left)
  let clear := move (bottom-r) "B" true ++
    String.join (List.replicate bottom "\r\x1b[K\x1b[A") ++ "\r\x1b[K"
  let wrap := if endCol == 0 && !(prompt ++ b.line).endsWith "\n" then "\n" else ""
  clear ++ prompt ++ (if colored then highlight prompt b.line else b.line) ++ wrap ++ move (endRow-row) "A" true ++
    "\r" ++ move col "C"

inductive Action where
  | more
  | doneLine (line : Option String)
  deriving Inhabited

structure Session where
  buf : Buffer := {}
  cols : Nat := 80
  colored : Bool := true
  chunk : Bytes := []
  out : Bytes := []
  action : Action := .more
  deriving Inhabited

def send (s : Session) (msg : String) : Session := { s with out := bytes msg }

def start (colored : Bool) (prompt : String) (cols : Nat) : Session :=
  send { cols, colored } (esc ++ "?2004h" ++ redraw colored prompt cols {} {})

def finish (prompt : String) (s : Session) (line : Option String) : Session :=
  let b := s.buf
  let last := if b.pos == b.line.length then ""
              else redraw s.colored prompt s.cols b { b with pos := b.line.length }
  send { s with action := .doneLine line }
    (redraw s.colored prompt s.cols b b ++ last ++ esc ++ "?2004l")

def feed (h : History) (prompt : String) (s : Session) (c : Char) : Session := Id.run do
  let b := s.buf
  if let some pasted := b.paste then
    let pasted := pasted.push c
    if pasted.endsWith "\x1b[201~" then
      let t := ((pasted.dropEnd 6).toString.replace "\r\n" "\n").replace "\r" "\n"
      let next := put { b with paste := none } t
      return send { s with buf := next } (redraw s.colored prompt s.cols b next)
    return { s with buf := { b with paste := some pasted } }
  let k := b.seq.push c
  if k == "\x1b" || k == esc || k == "\x1bO" || (k.startsWith esc && c.toNat < 64) then
    return { s with buf := { b with seq := k } }
  let b := { b with seq := "" }
  let s := { s with buf := b }
  if k == "\x1b[200~" then return { s with buf := { b with paste := some "" } }
  if k == "\x03" then
    let fresh := start s.colored prompt s.cols
    return { fresh with out := bytes "\x1b[?2004l\n^C\n" ++ fresh.out }
  if k == "\n" || k == "\r" then return finish prompt s (some b.line)
  if k == "\x04" && b.line.isEmpty then return finish prompt s none
  if k == "\t" then return send s "\x07"
  if k == "\x0c" then return send s ("\x1b[H\x1b[J" ++ redraw s.colored prompt s.cols {} b)
  let next := edit h b k
  if b.line == next.line && b.pos == next.pos && b.index == next.index then return s
  return send { s with buf := next } (redraw s.colored prompt s.cols b next)

def envCap : .envCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def colorSupport : FreeSys CoreCaps Bool := do
  let .ok env ← (FreeSys.call (PolyOp.getAttr .environ).toSys envCap :
    FreeSys CoreCaps (Ret (List (Bytes × Bytes)))) | return true
  if (env.lookup (bytes "NO_COLOR")).isSome then return false
  if (env.lookup (bytes "COLORTERM")).isSome then return true
  let some term := env.lookup (bytes "TERM") | return true
  return ((String.fromUTF8? term.toByteArray).getD "").contains "color"

def rawMode : FreeSys CoreCaps (Option Termios) := do
  let .ok old ← FreeSys.call (PolyOp.getAttr (.ttyAttr 0)).toSys ttyCap | return none
  if let .ok env ← FreeSys.call (PolyOp.getAttr .environ).toSys envCap then
    if env.any (fun (k,v) => k == bytes "TERM" &&
      [bytes "dumb",bytes "cons25",bytes "emacs"].contains v) then return none
  let .ok () ← FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now rawTermios)).toSys ttyCap
    | return none
  return some old

def width : FreeSys CoreCaps Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys ttyCap with
  | .ok w => return if w.cols > 0 then w.cols else 80
  | _ => return 80

def utfSize (b : UInt8) : Nat :=
  if b < 192 then 1 else if b < 224 then 2 else if b < 240 then 3 else 4

def nextStep (h : History) (prompt : String) (s : Session) :
    FreeSys CoreCaps (Session ⊕ Option String) := do
  if !s.out.isEmpty then
    match ← FreeSys.call (PolyOp.mutate (.stream 1 s.out.toByteArray none)).toSys fdCap with
    | .ok n => return if Nat.beq n 0 then .inr none else .inl { s with out := s.out.drop n }
    | .err .EINTR | .wouldBlock _ => return .inl s
    | _ => return .inr none
  if let .doneLine line := s.action then return .inr line
  if let first :: _ := s.chunk then
    let n := utfSize first
    if (s.chunk.take n).length == n then
      let part := (s.chunk.take n).toByteArray
      let ch := ((String.fromUTF8? part).getD "�").toList.head?.getD '�'
      let next := feed h prompt { s with chunk := s.chunk.drop n } ch
      return .inl { next with out := next.out.flatMap fun b => if b == 10 then [13,b] else [b] }
  match ← FreeSys.call (PolyOp.observe (.stream 0 8192 none)).toSys fdCap with
  | .ok ba =>
    if ba.size == 0 then return .inl (send { s with action := .doneLine none } "\x1b[?2004l")
    let cols ← width
    return .inl { s with chunk := s.chunk ++ ba.data.toList, cols }
  | .err .EINTR | .wouldBlock _ => return .inl s
  | _ => return .inr none

def cooked (prompt : String) : FreeSys CoreCaps (Option String) := do
  let _ ← FreeSys.call (PolyOp.mutate (.stream 1 prompt.toUTF8 none)).toSys fdCap
  match ← FreeSys.call (PolyOp.observe (.stream 0 8192 none)).toSys fdCap with
  | .ok ba =>
    if ba.size == 0 then return none
    let line := (String.fromUTF8? ba).getD ""
    return some (if line.endsWith "\n" then (line.dropEnd 1).toString else line)
  | _ => return none

abbrev ReadState := Option (Termios × Session)

def readLine (h : History) (prompt : String) :
    PosixMachine CoreCaps ReadState (Option String) :=
  ⟨none, fun
    | none => do
      match ← rawMode with
      | some old => return .inl (some (old, start (← colorSupport) prompt (← width)))
      | none => return .inr (← cooked prompt)
    | some (old,s) => do
      match ← nextStep h prompt s with
      | .inl next => return .inl (some (old,next))
      | .inr line =>
        let _ ← FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now old)).toSys ttyCap
        let _ ← FreeSys.call (PolyOp.mutate (.stream 1 "\n".toUTF8 none)).toSys fdCap
        return .inr line⟩

end RunKit.Editor
