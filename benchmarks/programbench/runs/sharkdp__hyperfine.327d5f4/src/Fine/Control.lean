import Fine.Script
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Fine.Control
open Fine.Script LojitaCtx.Posix

-- Control syntax only. Strings at leaves and in list headers are *source*,
-- not expanded words. Single pipes belong to the leaf pipeline interpreter.
inductive Tree where
  | skip
  | line (cmd : String)
  | seq (a b : Tree)
  | branch (cond yes no : Tree)
  | each (var values : String) (body : Tree)
  | guarded (g : Guard) (lhs rhs : Tree)
  | repeatIf (whenOk : Bool) (cond body : Tree)
  deriving Inhabited, Repr, BEq

private inductive Sep where
  | semi | nl | andIf | orIf
  deriving BEq

private inductive Tok where
  | word (gap raw : String)
  | pipe (gap : String)
  | comment (gap raw : String)
  | cut (sep : Sep)

-- A quote inside a substitution is local to it, even if the substitution
-- itself is inside double quotes. An arithmetic close consumes both ')'s.
private inductive Nest where
  | single | double | tick | sub | paren | math | mathParen | param | comment
  deriving BEq

private def Nest.unclosed : Nest → String
  | .single => "unterminated single quote"
  | .double => "unterminated double quote"
  | .tick => "unterminated backtick substitution"
  | .sub | .paren => "unterminated command substitution"
  | .math | .mathParen => "unterminated arithmetic expression"
  | .param => "unterminated parameter expansion"
  | .comment => "unterminated substitution"

private structure Buf where
  raw : List Char := []
  gap : List Char := []
  toks : List Tok := []

private def spelling (r : List Char) := String.ofList r.reverse

private def Buf.put (b : Buf) (c : Char) : Buf := { b with raw := c :: b.raw }

private def Buf.pair (b : Buf) (c d : Char) : Buf := { b with raw := d :: c :: b.raw }

private def Buf.word (b : Buf) : Buf :=
  if b.raw.isEmpty then b else
    { toks := .word (spelling b.gap) (spelling b.raw) :: b.toks }

private def Buf.note (b : Buf) : Buf :=
  { toks := .comment (spelling b.gap) (spelling b.raw) :: b.toks }

private def Buf.sep (b : Buf) (k : Sep) : Buf := { toks := .cut k :: b.word.toks }

private def Buf.bar (b : Buf) : Buf :=
  let w := b.word
  { toks := .pipe (spelling w.gap) :: w.toks }

private def Buf.blank (b : Buf) (c : Char) : Buf :=
  let w := b.word
  { w with gap := c :: w.gap }

private def commandContext : Option Nest → Bool
  | none | some .sub | some .paren | some .tick => true
  | _ => false

private def beginsWordAfter (c : Char) : Bool :=
  c.isWhitespace || c == ';' || c == '|' || c == '&' || c == '<' || c == '>'

-- Each recursive call consumes input. No scanning of (or evaluation in) a
-- host shell; no split-and-rejoin on ';' or on operators in protected text.
private def lex : (cs : List Char) → List Nest → Bool → Buf → Except String (List Tok)
  | [], [], _, b => .ok b.word.toks.reverse
  | [], [.comment], _, b => .ok b.note.toks.reverse
  | [], .comment :: n :: _, _, _ => .error n.unclosed
  | [], n :: _, _, _ => .error n.unclosed
  | c :: cs, stack, atWord, b =>
    let q := stack.head?
    if q == some .comment then
      if c != '\n' then lex cs stack false (b.put c)
      else if stack.tail.isEmpty then lex cs [] true (b.note.sep .nl)
      else lex cs stack.tail true (b.put c)
    else if q == some .single then
      lex cs (if c == '\'' then stack.tail else stack) false (b.put c)
    else if c == '\\' then
      match cs with
      | [] => .error "dangling escape"
      | d :: ds =>
        if d == '\n' && stack.isEmpty && b.raw.isEmpty then
          lex ds stack atWord { b with gap := d :: c :: b.gap }
        else lex ds stack (d == '\n' && atWord) (b.pair c d)
    else if c == '$' then
      match cs with
      | '(' :: '(' :: ds =>
        lex ds (.math :: stack) false ((b.pair '$' '(').put '(')
      | '(' :: ds => lex ds (.sub :: stack) true (b.pair '$' '(')
      | '{' :: ds => lex ds (.param :: stack) false (b.pair '$' '{')
      | ds => lex ds stack false (b.put c)
    else if c == '"' then
      lex cs (if q == some .double then stack.tail else .double :: stack) false (b.put c)
    else if c == '`' then
      if q == some .tick then lex cs stack.tail false (b.put c)
      else lex cs (.tick :: stack) true (b.put c)
    else if q == some .double then lex cs stack false (b.put c)
    else if c == '\'' then lex cs (.single :: stack) false (b.put c)
    else if c == '#' && atWord && commandContext q then
      lex cs (.comment :: stack) false ((if stack.isEmpty then b.word else b).put c)
    else if c == '<' && commandContext q && cs.head? == some '<' then
      .error "here documents are not supported"
    else if c == '(' then
      match q, cs with
      | some .math, ds | some .mathParen, ds => lex ds (.mathParen :: stack) false (b.put c)
      | none, '(' :: ds => lex ds (.math :: stack) false (b.pair '(' '(')
      | none, _ => .error "subshells and function definitions are not supported"
      | some .sub, ds | some .paren, ds | some .tick, ds =>
        lex ds (.paren :: stack) true (b.put c)
      | _, ds => lex ds stack false (b.put c)
    else if c == ')' then
      match q, cs with
      | some .math, ')' :: ds => lex ds stack.tail false (b.pair ')' ')')
      | some .math, _ => .error "expected '))' after arithmetic expression"
      | some .mathParen, ds | some .sub, ds | some .paren, ds =>
        lex ds stack.tail false (b.put c)
      | none, _ => .error "unexpected ')'"
      | _, ds => lex ds stack false (b.put c)
    else if c == '}' && q == some .param then lex cs stack.tail false (b.put c)
    else if !stack.isEmpty then lex cs stack (beginsWordAfter c) (b.put c)
    else if c == '\n' then lex cs [] true (b.sep .nl)
    else if c.isWhitespace then lex cs [] true (b.blank c)
    else if c == ';' then lex cs [] true (b.sep .semi)
    else if c == '|' then
      match cs with
      | '|' :: ds => lex ds [] true (b.sep .orIf)
      | ds => lex ds [] true b.bar
    else if c == '&' then
      match cs with
      | '&' :: ds => lex ds [] true (b.sep .andIf)
      | _ => .error "background commands are not supported"
    else if c == '<' || c == '>' then
      match cs with
      | '&' :: ds => lex ds [] true (b.pair c '&')
      | ds => lex ds [] true (b.put c)
    else lex cs [] false (b.put c)
termination_by structural cs _ _ _ => cs

-- 'older' holds whole lists to the left of a separator. 'waiting' holds the
-- left operand and operator of the unfinished AND-OR list. Thus && and ||
-- group equally, to the left, and bind more tightly than a list separator.
private structure Acc where
  older : Option Tree := none
  waiting : Option (Tree × Guard) := none

private def Acc.operand (a : Acc) (t : Tree) : Tree :=
  match a.waiting with
  | none => t
  | some (l, g) => .guarded g l t

private def Acc.finish (a : Acc) (t : Tree) : Tree :=
  let rhs := a.operand t
  match a.older with
  | none => rhs
  | some lhs => .seq lhs rhs

private def Acc.required (a : Acc) (what : String) : Except String Tree :=
  if a.waiting.isSome then .error "missing right operand of && or ||"
  else a.older.elim (.error ("missing " ++ what)) Except.ok

private abbrev Arms := List (Tree × Tree)

private inductive Block where
  | ifTest (outer : Acc) (arms : Arms)
  | ifYes (outer : Acc) (arms : Arms) (cond : Tree)
  | ifElse (outer : Acc) (arms : Arms)
  | loopTest (outer : Acc) (whenOk : Bool)
  | loopBody (outer : Acc) (whenOk : Bool) (cond : Tree)
  | forBody (outer : Acc) (v items : String)

private inductive Reading where
  | ready
  | leaf (chunks : List String) (afterPipe : Bool)
  | closed (cmd : Tree)
  | forName
  | forIn (name : String)
  | forItems (name : String) (chunks : List String)
  | forDo (name items : String)

private structure Parser where
  read : Reading := .ready
  acc : Acc := {}
  blocks : List Block := []

private def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | h :: t => (h == '_' || h.isAlpha) && t.all (fun c => c == '_' || c.isAlphanum)

private def assembled (chunks : List String) : String := String.join chunks.reverse

private def wrapArms (as_ : Arms) (no : Tree) : Tree :=
  as_.foldl (fun acc (c,y) => .branch c y acc) no

private def Parser.openBlock (p : Parser) (f : Block) : Parser :=
  { blocks := f :: p.blocks }

private def Parser.keyword (p : Parser) (raw : String) : Except String Parser := do
  -- An escaped physical newline is not part of a reserved word's spelling.
  let w := raw.replace "\\\n" ""
  match w with
  | "if" => return p.openBlock (.ifTest p.acc [])
  | "then" =>
    let .ifTest o arms :: fs := p.blocks | throw "unexpected 'then'"
    let c ← p.acc.required "if/elif test"
    return { blocks := .ifYes o arms c :: fs }
  | "elif" =>
    let .ifYes o arms c :: fs := p.blocks | throw "unexpected 'elif'"
    let y ← p.acc.required "then body"
    return { blocks := .ifTest o ((c,y)::arms) :: fs }
  | "else" =>
    let .ifYes o arms c :: fs := p.blocks | throw "unexpected 'else'"
    let y ← p.acc.required "then body"
    return { blocks := .ifElse o ((c,y)::arms) :: fs }
  | "fi" =>
    match p.blocks with
    | .ifYes o arms c :: fs =>
      let y ← p.acc.required "then body"
      return ⟨.closed (wrapArms ((c,y)::arms) .skip), o, fs⟩
    | .ifElse o arms :: fs =>
      let n ← p.acc.required "else body"
      return ⟨.closed (wrapArms arms n), o, fs⟩
    | _ => throw "unexpected 'fi'"
  | "while" | "until" => return p.openBlock (.loopTest p.acc (w == "while"))
  | "for" => return { p with read := .forName }
  | "do" =>
    let .loopTest o whenOk :: fs := p.blocks | throw "unexpected 'do'"
    let c ← p.acc.required "while/until test"
    return { blocks := .loopBody o whenOk c :: fs }
  | "done" =>
    match p.blocks with
    | .loopBody o whenOk c :: fs =>
      let b ← p.acc.required "loop body"
      return ⟨.closed (.repeatIf whenOk c b), o, fs⟩
    | .forBody o v vs :: fs =>
      let b ← p.acc.required "for body"
      return ⟨.closed (.each v vs b), o, fs⟩
    | _ => throw "unexpected 'done'"
  | "case" | "esac" | "function" | "{" | "}" | "[[" =>
    throw ("unsupported compound command: " ++ w)
  | _ => return { p with read := .leaf [raw] false }

private def Parser.onWord (p : Parser) (gap raw : String) : Except String Parser := do
  match p.read with
  | .ready => p.keyword raw
  | .leaf parts _ => return { p with read := .leaf (raw :: gap :: parts) false }
  | .closed _ => throw "expected separator after compound command"
  | .forName =>
    let v := raw.replace "\\\n" ""
    if !identifier v then throw "expected a variable name after 'for'"
    return { p with read := .forIn v }
  | .forIn v =>
    if raw.replace "\\\n" "" != "in" then throw "expected 'in' after for variable"
    return { p with read := .forItems v [] }
  | .forItems v parts =>
    return { p with read := .forItems v (if parts.isEmpty then [raw] else raw :: gap :: parts) }
  | .forDo v vs =>
    if raw.replace "\\\n" "" != "do" then throw "expected 'do' after for list"
    return p.openBlock (.forBody p.acc v vs)

private def Parser.commit (p : Parser) (k : Sep) (t : Tree) : Parser :=
  let a : Acc := match k with
    | .nl | .semi => { older := some (p.acc.finish t) }
    | .andIf | .orIf =>
      { p.acc with waiting := some (p.acc.operand t, if k == .andIf then .onSuccess else .onFailure) }
  { p with read := .ready, acc := a }

private def Parser.onCut (p : Parser) (k : Sep) : Except String Parser := do
  match p.read with
  | .leaf parts false => return p.commit k (.line (assembled parts))
  | .closed t => return p.commit k t
  | .leaf parts true =>
    if k == .nl then return { p with read := .leaf ("\n" :: parts) true }
    throw "missing pipeline command"
  | .forItems v parts =>
    if k == .nl || k == .semi then return { p with read := .forDo v (assembled parts) }
    throw "unexpected operator in for list"
  | .ready | .forIn _ | .forDo .. =>
    if k == .nl then return p
    throw "unexpected separator or missing command"
  | .forName => throw "missing for variable"

private def Parser.token (p : Parser) : Tok → Except String Parser
  | .word gap raw => p.onWord gap raw
  | .cut k => p.onCut k
  | .pipe gap => match p.read with
    | .leaf parts false => .ok { p with read := .leaf ("|" :: gap :: parts) true }
    | _ => .error "unexpected pipe"
  | .comment gap raw => match p.read with
    | .leaf parts pending => .ok { p with read := .leaf (raw :: gap :: parts) pending }
    | _ => .ok p

def parse (s : String) : Except String Tree := do
  let tokens ← lex s.toList [] true {}
  let p ← tokens.foldlM Parser.token {}
  if !p.blocks.isEmpty then throw "unexpected end of compound command"
  match p.read with
  | .ready =>
    if p.acc.waiting.isSome then throw "missing right operand of && or ||"
    return p.acc.older.getD .skip
  | .leaf parts false => return p.acc.finish (.line (assembled parts))
  | .leaf _ true => throw "missing pipeline command"
  | .closed t => return p.acc.finish t
  | _ => throw "incomplete for header"

structure Actions (M : Type → Type) (S : Type) where
  execLine : S → String → M S
  exitCode : S → Int
  stopped : S → Bool
  success : S → S
  values : S → String → M (List String)
  setVar : S → String → String → S

-- Defunctionalized continuations. A back edge schedules another test; it
-- never recurses inside FreeSys.bind. One round performs at most one action
-- returning a FreeSys tree, and never runs both sides of a decision.
inductive Work (S : Type) where
  | run (t : Tree)
  | gate (g : Guard) (rhs : Tree)
  | choose (yes no : Tree)
  | tested (whenOk : Bool) (cond body : Tree) (lastBody : Option S)
  | again (whenOk : Bool) (cond body : Tree)
  | items (var : String) (todo : List String) (body : Tree)

abbrev ControlState (S : Type) := S × List (Work S)
private abbrev Round (S : Type) := FreeSys CoreCaps (ControlState S ⊕ S)

private def resume {S : Type} (s : S) (k : List (Work S)) : Round S :=
  .pure (.inl (s, k))

private def permits (code : Int) : Guard → Bool
  | .always => true
  | .onSuccess => code == 0
  | .onFailure => code != 0

private def advance {S : Type} (d : Actions (FreeSys CoreCaps) S)
    (finishLoop : S → S → S) (cursor : ControlState S) : Round S :=
  let (s, todo) := cursor
  if d.stopped s then .pure (.inr s) else
  match todo with
  | [] => .pure (.inr s)
  | .run .skip :: k => resume (d.success s) k
  | .run (.line c) :: k => (d.execLine s c).bind fun s' => resume s' k
  | .run (.seq a b) :: k => resume s (.run a :: .run b :: k)
  | .run (.guarded g a b) :: k => resume s (.run a :: .gate g b :: k)
  | .gate g b :: k => resume s (if permits (d.exitCode s) g then .run b :: k else k)
  | .run (.branch c y n) :: k => resume s (.run c :: .choose y n :: k)
  | .choose y n :: k => resume s (.run (if d.exitCode s == 0 then y else n) :: k)
  | .run (.each v vs b) :: k =>
    (d.values s vs).bind fun xs => resume (d.success s) (.items v xs b :: k)
  | .items _ [] _ :: k => resume s k
  | .items v (x :: xs) b :: k => resume (d.setVar s v x) (.run b :: .items v xs b :: k)
  | .run (.repeatIf ok c b) :: k => resume s (.run c :: .tested ok c b none :: k)
  | .tested ok c b last :: k =>
    if (d.exitCode s == 0) == ok then resume s (.run b :: .again ok c b :: k)
    else resume (match last with | none => d.success s | some prev => finishLoop prev s) k
  | .again ok c b :: k => resume s (.run c :: .tested ok c b (some s) :: k)

-- Last-body status (zero for no iterations), not the terminating test's
-- status. Keep the final test state whenever the Actions API can express
-- that result. For *different nonzero body status*, only the saved body
-- state is guaranteed to have the right code.
private def loopResult {S : Type} (d : Actions (FreeSys CoreCaps) S) (last tested : S) : S :=
  if d.exitCode last == d.exitCode tested then tested
  else if d.exitCode last == 0 then d.success tested
  else last

def machine {S : Type} (d : Actions (FreeSys CoreCaps) S) (t : Tree) (s : S) :
    PosixMachine CoreCaps (ControlState S) S :=
  ⟨(s, [.run t]), advance d (loopResult d)⟩

-- For workers that can set an arbitrary status, preserve *all* final-test
-- side effects even when restoring a different nonzero last-body code.
def machineWithExitCode {S : Type} (d : Actions (FreeSys CoreCaps) S)
    (setCode : S → Int → S) (t : Tree) (s : S) : PosixMachine CoreCaps (ControlState S) S :=
  ⟨(s, [.run t]), advance d (fun last tested => setCode tested (d.exitCode last))⟩

theorem stopped_returns {S : Type} (d : Actions (FreeSys CoreCaps) S) (t : Tree) (s : S)
    (k : List (Work S)) (h : d.stopped s = true) :
    (machine d t s).step (s, k) = .pure (.inr s) := by
  simp [machine, advance, h]

theorem skipped_guard_keeps_state {S : Type} (d : Actions (FreeSys CoreCaps) S) (t : Tree) (s : S)
    (k : List (Work S)) (h : d.stopped s = false) (g : Guard) (rhs : Tree)
    (skipIt : (match g with
      | .always => true | .onSuccess => d.exitCode s == 0 | .onFailure => d.exitCode s != 0) = false) :
    (machine d t s).step (s, .gate g rhs :: k) = .pure (.inl (s, k)) := by
  change permits (d.exitCode s) g = false at skipIt
  simp [machine, advance, resume, h, skipIt]

end Fine.Control
