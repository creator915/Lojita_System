import Hush.Types
namespace Hush.Parse
open Hush.Types

private structure Cursor where
  rest : List Tok
  revDiags : List Diag := []

private abbrev P := StateM Cursor

-- Peek past lexer errors only when the parser actually asks for the token.
-- Both error sources consequently share one discovery-ordered log.
private def skipErrors : List Tok → List Diag → Cursor
  | [], ds => ⟨[], ds⟩
  | t :: ts, ds =>
    if t.kind == "err" then skipErrors ts (⟨t.pos, t.text⟩ :: ds)
    else ⟨t :: ts, ds⟩

private def peek : P (Option Tok) := fun s =>
  let s' := skipErrors s.rest s.revDiags
  (s'.rest.head?, s')

-- Used only after a successful peek (which leaves the token at the head).
private def advance : P Unit := modify fun s => { s with rest := s.rest.drop 1 }

private def note (p : Pos) (msg : String) : P Unit :=
  modify fun s => { s with revDiags := ⟨p, msg⟩ :: s.revDiags }

-- Each unsatisfied grammar expectation reports its own EOF. In particular a
-- missing ')' and a missing 'end' are two diagnostics, not one.
private def atEof : P Unit := note {} "unexpected end of file"

private def surface (t : Tok) := if t.raw == "" then t.text else t.raw
private def quoted (s : String) := "'" ++ s ++ "'"

private def expected (t : Tok) (what : String) : P Unit :=
  note t.pos ("unexpected " ++ quoted (surface t) ++ ", expected " ++ what)

private def syntaxKind (t : Tok) := t.kind == "sym" || t.kind == "kw"
private def isTk (t : Tok) (s : String) := syntaxKind t && t.text == s
private def inSet (t : Tok) (ss : List String) := syntaxKind t && ss.contains t.text

private def accept (x : String) : P Bool := do
  match ← peek with
  | some t => if isTk t x then advance; return true else return false
  | none => return false

-- A missing keyword is inserted for recovery.  The unconsumed token can be
-- the first statement of the following block.
private def expect (x : String) : P Bool := do
  match ← peek with
  | some t =>
    if isTk t x then advance; return true
    else expected t (quoted x); return false
  | none => atEof; return false

private def bad (p : Pos) := leaf "bad" "" p
private def broken (v : Node) := v.tag == "bad"
private def badName := "***ill-formed***"

-- Distinguish an unconsumed unexpected token from a production which has
-- already synchronized, and from a *parsed* placeholder inside delimiters.
-- Only the owner (list, block, group, etc.) chooses how to recover.
private inductive Attempt where
  | ok (v : Node)
  | missing (p : Pos)
  | invalid (p : Pos)

private def Attempt.tree : Attempt → Node
  | .ok v => v
  | .missing p | .invalid p => bad p

private def Attempt.succeeded : Attempt → Bool
  | .ok _ => true
  | _ => false

private def identifier : P Node := do
  match ← peek with
  | none => atEof; return bad {}
  | some t =>
    if t.kind == "id" then advance; return leaf "id" t.text t.pos
    else expected t "identifier"; return leaf "id" badName t.pos

private def openerMate (t : Tok) : Option String :=
  if !syntaxKind t then none else
  match t.text with
  | "(" => some ")"
  | "[" | "@[" => some "]"
  | "{" | "${" | "&{" => some "}"
  | _ => none

-- Stop at unrelated closing delimiters. A failed ')' or ']' should not
-- swallow the next statement; a failed 'end' after a return *does* own
-- the leftover statements up to its matching end, including nested blocks.
private def skipThroughAux (want : String) (ownBranches : Bool) : Nat → List String → P Unit
  | 0, _ => pure ()
  | n+1, nest => do
    let some t ← peek | return ()
    if isTk t (nest.head?.getD want) then
      advance
      match nest with
      | [] => return ()
      | _ :: more => skipThroughAux want ownBranches n more
    else
      if inSet t [")", "]", "}", "end"] then return ()
      if inSet t ["else", "elseif"] && (want != "end" || (nest.isEmpty && !ownBranches)) then
        return ()
      if want != "end" && nest.isEmpty &&
          inSet t ["let", "return", "break", "while", "for", "if", "then", "do"] then return ()
      advance
      let mate := if want == "end" && inSet t ["if", "while", "for", "function"] then some "end"
                  else openerMate t
      skipThroughAux want ownBranches n (match mate with | none => nest | some x => x :: nest)

private def skipThrough (n : Nat) (want : String) (ownBranches := false) : P Unit :=
  skipThroughAux want ownBranches n []

private def close (n : Nat) (x : String) : P Bool := do
  if ← expect x then return true
  skipThrough n x
  return false

private structure Series where
  items : List Node
  ok : Bool

-- A bad element does not poison a closed list. A bad closing delimiter
-- invalidates the list as an expression, but leaves its parsed items
-- available to the function-parameter grammar for recovery.
private def seriesLoop (item : P Node) (closer : String) (opened : Bool) :
    Nat → List Node → P Series
  | 0, acc => pure ⟨acc.reverse, false⟩
  | n+1, acc => do
    if ← accept closer then return ⟨acc.reverse, true⟩
    let some _ ← peek | atEof; return ⟨acc.reverse, false⟩
    let v ← item
    let acc' := v :: acc
    if ← accept "," then seriesLoop item closer opened n acc'
    else
      let matched ← if opened then close (n+1) closer else expect closer
      return ⟨acc'.reverse, matched⟩

private def series (n : Nat) (closer : String) (item : P Node) (opened := true) : P Series :=
  seriesLoop item closer opened n []

private def blockItems (one : P Attempt) (stops : List String) :
    Nat → List Node → P (List Node)
  | 0, acc => pure acc.reverse
  | n+1, acc => do
    let some t ← peek | return acc.reverse
    if inSet t stops then return acc.reverse
    let r ← one
    if let .missing _ := r then
      -- Skip exactly the offending token, unless our caller owns it. This
      -- also applies to a missing RHS after a successfully consumed prefix.
      if (← peek).any (fun u => !(inSet u stops)) then advance
    let acc' := r.tree :: acc
    if isTk t "return" then return acc'.reverse
    blockItems one stops n acc'

private def block (n : Nat) (one : P Attempt) (stops : List String) (fallback : Pos) :
    P Node := do
  let p := ((← peek).map (·.pos)).getD fallback
  let xs ← blockItems one stops n []
  return .mk "block" "" p xs

-- A return closes even the outermost block. If input remains, parsing
-- starts a fresh root; diagnostics accumulated in the old root survive.
private def topBlock (n : Nat) (one : P Attempt) : Nat → P Node
  | 0 => pure (.mk "block" "" {} [])
  | left+1 => do
    let b ← block n one [] {}
    if (← peek).isNone then return b
    topBlock n one left

private def cmdLeaf (t : Tok) : Node :=
  if t.kind == "word" || isTk t "&" then .mk "word" (surface t) t.pos t.parts
  else if t.kind == "fd" then leaf "fd" t.text t.pos
  else leaf "sym" t.text t.pos

private def argTk (t : Tok) := t.kind == "word" || t.kind == "fd" || isTk t "&"
private def outputOp (t : Tok) := inSet t [">", ">>"]
private def redirOp (t : Tok) := inSet t ["<", "<<", ">", ">>", "<&", ">&"]

-- In argument position a decimal is still a word unless it introduces an
-- output redirection. Use the raw spelling so e.g. "2" in quotes is not
-- reinterpreted. Explicit descriptors from the lexer are authoritative.
private def fdSource? (t : Tok) : Option Node :=
  if t.kind == "fd" then some (cmdLeaf t)
  else if t.kind == "word" && !t.raw.isEmpty && t.raw.toList.all Char.isDigit then
    match t.raw.toNat? with
    | some i => if i < 256 then some (leaf "fd" (toString i) t.pos) else none
    | none => none
  else none

private def envWord (t : Tok) : Bool :=
  t.kind == "word" && (match t.raw.splitOn "=" with
    | name :: _ :: _ =>
      match name.toList with
      | c :: cs => (c.isAlpha || c == '_') &&
          cs.all (fun x => x.isAlpha || x.isDigit || x == '_')
      | _ => false
    | _ => false)

-- The renderer takes a flat stream. Buffer environment words until there
-- is a program name, and a redirect (operator and optional source) until
-- there is a target. Failed prefixes can then be replaced atomically.
private inductive CmdPhase where
  | first | afterSep | afterPipe | args | redirs | marked
  | envWords (revWords : List Node)
  | target (revPrefix : List Node)

private def badStage (p : Pos) (rev : List Node) : List Node :=
  leaf "sym" "?" p :: leaf "wordBad" badName p :: rev

private def command (start : Tok) (rev : List Node) : Node :=
  .mk "cmd" start.text start.pos rev.reverse

private def badCommand (start : Tok) (p : Pos) : Node := command start (badStage p [])

private def cmdLoop (start : Tok) : Nat → CmdPhase → List Node → P Node
  | 0, _, _ => pure (badCommand start start.pos)
  | n+1, q, acc => do
    let some t ← peek | do
      -- An unterminated stage and its block each need a terminator. A
      -- marked (or already recovered) stage only needs the closing brace.
      match q with
      | .marked => pure ()
      | _ => atEof
      atEof
      return badCommand start start.pos
    match q with
    | .first | .afterSep | .afterPipe | .envWords _ =>
      if isTk t "}" then
        if let .first := q then
          note t.pos "empty command block"
          advance
          return badCommand start t.pos
        if let .afterSep := q then
          advance
          return command start acc
      let envs := match q with | .envWords xs => xs | _ => []
      if argTk t then
        advance
        if envWord t then return ← cmdLoop start n (.envWords (cmdLeaf t :: envs)) acc
        let prog := if t.kind == "fd" then .mk "word" (surface t) t.pos [leaf "lit" (surface t) t.pos] else cmdLeaf t
        return ← cmdLoop start n .args (prog :: (envs ++ acc))
      -- The missing-stage recovery (unlike a missing redirect target)
      -- consumes the offender, even if it was the command's closing brace.
      expected t "argument"
      advance
      cmdLoop start n .marked (badStage t.pos acc)
    | .target revPrefix =>
      if argTk t then
        advance
        return ← cmdLoop start n .redirs (cmdLeaf t :: (revPrefix ++ acc))
      expected t "argument"
      cmdLoop start n .redirs (leaf "redirBad" badName t.pos :: acc)
    | .args | .redirs | .marked =>
      if isTk t "}" then advance; return command start acc
      if isTk t ";" then advance; return ← cmdLoop start n .afterSep (cmdLeaf t :: acc)
      if isTk t "|" then advance; return ← cmdLoop start n .afterPipe (cmdLeaf t :: acc)
      if let .marked := q then
        expected t (quoted "}")
        skipThrough (n+1) "}"
        return badCommand start t.pos
      if isTk t "?" then advance; return ← cmdLoop start n .marked (cmdLeaf t :: acc)
      if redirOp t then
        advance
        return ← cmdLoop start n (.target [cmdLeaf t]) acc
      if isTk t "<<<" then
        -- Also accept a coalesced spelling from a lexer. The grammar reads
        -- '<<' with a missing argument, followed by the third '<'.
        let u := { t with text := "<", raw := "<", pos := { t.pos with col := t.pos.col + 2 } }
        expected u "argument"
        advance
        return ← cmdLoop start n (.target [cmdLeaf u]) (leaf "redirBad" badName u.pos :: acc)
      if let some fd := fdSource? t then
        advance
        if let some op ← peek then
          if redirOp op then
            if (fd.val.toNat?.getD 256) >= 256 then
              expected t "output redirection"
              return ← cmdLoop start n .redirs (leaf "redirBad" badName t.pos :: acc)
            advance
            if outputOp op then return ← cmdLoop start n (.target [cmdLeaf op, fd]) acc
            expected op "output redirection"
            return ← cmdLoop start n .redirs (leaf "redirBad" badName op.pos :: acc)
      else advance
      if let .args := q then
        if argTk t then return ← cmdLoop start n .args (cmdLeaf t :: acc)
      expected t "output redirection"
      cmdLoop start n .redirs (leaf "redirBad" badName t.pos :: acc)

-- Higher precedence numbers bind more tightly. Postfixes are handled before
-- the infix table, also when parsing the argument of a prefix operator.
private def binding (t : Tok) : Nat :=
  if !syntaxKind t then 0 else
  match t.text with
  | "or" => 1
  | "and" => 2
  | "==" | "!=" => 3
  | "<" | "<=" | ">" | ">=" => 4
  | "++" => 5
  | "+" | "-" => 6
  | "*" | "/" | "%" => 7
  | _ => 0

private def literal (t : Tok) : Option Node :=
  if ["id", "int", "float", "str", "byte"].contains t.kind then
    some (leaf t.kind t.text t.pos)
  else if inSet t ["nil", "true", "false", "self"] then
    some (leaf "lit" t.text t.pos)
  else none

-- Recover a substituted 'in' when an identifier in the separator slot
-- precedes another bare operand ("for k of xs ..."). Otherwise insert
-- the missing keyword and leave a potential iterator, e.g. "for k xs do".
private def forSeparator : P Unit := do
  if ← expect "in" then return
  match (← get).rest with
  | u :: v :: _ => if u.kind == "id" && (literal v).isSome then advance
  | _ => pure ()

private def fieldItem (value : P Attempt) : P Node := do
  let k ← identifier
  let colon ← expect ":"
  let v ← value
  if colon && v.succeeded then return .mk "pair" k.val k.pos [v.tree]
  return .mk "pair" badName k.pos [bad v.tree.pos]

private def functionBody (n : Nat) (one : P Attempt) (kw : Tok) : P Attempt := do
  let pp := ((← peek).map (·.pos)).getD kw.pos
  let opened ← expect "("
  -- Without an opener the unexpected token can itself be a parameter.
  -- Do not scan for a matching delimiter that was never opened.
  let ps ← series n ")" identifier opened
  let body ← block n one ["end"] kw.pos
  if !(← close n "end") then return .invalid kw.pos
  return .ok (.mk "function" "" kw.pos [.mk "params" "" pp ps.items, body])

private def atom (n : Nat) (sub : Nat → P Attempt) (one : P Attempt) (t : Tok) : P Attempt := do
  if let some v := literal t then advance; return .ok v
  if inSet t ["not", "-"] then
    advance
    let r ← sub 8
    let .ok v := r | return r
    return .ok (.mk "un" t.text t.pos [v])
  if isTk t "(" then
    advance
    let v ← sub 1
    if ← close n ")" then return .ok v.tree
    return .invalid t.pos
  if isTk t "[" then
    advance
    let vs ← series n "]" (Attempt.tree <$> sub 1)
    if vs.ok then return .ok (.mk "array" "" t.pos vs.items)
    return .invalid t.pos
  if isTk t "@[" then
    advance
    let fs ← series n "]" (fieldItem (sub 1))
    if fs.ok then return .ok (.mk "dict" "" t.pos fs.items)
    return .invalid t.pos
  if isTk t "function" then advance; return ← functionBody n one t
  if inSet t ["{", "${", "&{"] then advance; return .ok (← cmdLoop t n .first [])
  expected t "expression"
  return .missing t.pos

private def asStatement (rhs : P Attempt) (l : Attempt) : P Attempt := do
  let .ok lhs := l | return l
  let some t ← peek | return l
  if !isTk t "=" then return l
  advance
  let r ← rhs
  let .ok v := r | return r
  return .ok (.mk "assign" "" t.pos [lhs, v])

private def loopBody (n : Nat) (one : P Attempt)
    (tag name : String) (p : Pos) (test : Attempt) : P Attempt := do
  let _ ← expect "do"
  let body ← block n one ["end"] p
  if !(← close n "end") || !test.succeeded then return .invalid p
  return .ok (.mk tag name p [test.tree, body])

mutual
  private def expr : Nat → Nat → P Attempt
    | 0, _ => pure (.invalid {})
    | n+1, minBP => do
      let some t ← peek | atEof; return .missing {}
      let v ← if isTk t "if" then ifBranch n t else atom n (expr n) (stmt n) t
      more n minBP v

  private def more : Nat → Nat → Attempt → P Attempt
    | 0, _, l => pure l
    | n+1, minBP, l => do
      let .ok lhs := l | return l
      let some t ← peek | return l
      if isTk t "(" then
        advance
        let args ← series n ")" (Attempt.tree <$> expr n 1)
        if !args.ok then return .invalid t.pos
        return ← more n minBP (.ok (.mk "call" "" t.pos (lhs :: args.items)))
      if isTk t "[" then
        advance
        let key ← expr n 1
        let ok ← close n "]"
        if !ok || !key.succeeded then return .invalid t.pos
        return ← more n minBP (.ok (.mk "index" "" t.pos [lhs, key.tree]))
      if isTk t "." then
        advance
        let k ← identifier
        if broken k || k.val == badName then advance; return .invalid k.pos
        return ← more n minBP (.ok (.mk "dot" k.val t.pos [lhs, leaf "key" k.val k.pos]))
      if isTk t "?" then
        advance
        return ← more n minBP (.ok (.mk "try" "" t.pos [lhs]))
      let prec := binding t
      if prec < minBP then return l
      advance
      let r ← expr n (prec+1)
      let .ok rhs := r | return r
      more n minBP (.ok (.mk "bin" t.text t.pos [lhs, rhs]))

  private def stmt : Nat → P Attempt
    | 0 => pure (.invalid {})
    | n+1 => do
      let some t ← peek | atEof; return .missing {}
      if isTk t "let" then
        advance
        let k ← identifier
        if broken k then return .invalid k.pos
        let r ← if ← accept "=" then expr n 1 else pure (.ok (leaf "lit" "nil" k.pos))
        let .ok v := r | return r
        return .ok (.mk "let" k.val k.pos [v])
      if isTk t "function" then
        advance
        if (← peek).any (·.kind == "id") then
          let k ← identifier
          let r ← functionBody n (stmt n) t
          let .ok f := r | return r
          return .ok (.mk "let" k.val k.pos [f])
        let f ← functionBody n (stmt n) t
        let lhs ← more n 1 f
        return ← asStatement (expr n 1) lhs
      if isTk t "while" then
        advance
        let c ← expr n 1
        return ← loopBody n (stmt n) "while" "" t.pos c
      if isTk t "for" then
        advance
        let k ← identifier
        if broken k then return .invalid k.pos
        forSeparator
        let iter ← expr n 1
        return ← loopBody n (stmt n) "for" k.val k.pos iter
      if isTk t "return" then
        advance
        if (← peek).any (fun u => inSet u ["end", "else", "elseif"]) then
          return .ok (.mk "return" "" t.pos [])
        let r ← expr n 1
        let .ok v := r | return r
        return .ok (.mk "return" "" t.pos [v])
      if isTk t "break" then
        advance
        return .ok (leaf "break" "" t.pos)
      let lhs ← expr n 1
      asStatement (expr n 1) lhs

  -- The if/elseif token is still under the cursor. An elseif tail owns
  -- the original if's 'end'; no second 'end' is read.
  private def ifBranch : Nat → Tok → P Attempt
    | 0, t => pure (.invalid t.pos)
    | n+1, t => do
      advance
      let c ← expr n 1
      let _ ← expect "then"
      let yes ← block n (stmt n) ["else", "elseif", "end"] t.pos
      let some delim ← peek | atEof; return .invalid t.pos
      if isTk delim "elseif" then
        let nxt ← ifBranch n delim
        if !nxt.succeeded || !c.succeeded then return .invalid t.pos
        return .ok (.mk "if" "" t.pos [c.tree, yes, .mk "block" "" delim.pos [nxt.tree]])
      if isTk delim "else" then
        advance
        let no ← block n (stmt n) ["end"] delim.pos
        if !(← close n "end") || !c.succeeded then return .invalid t.pos
        return .ok (.mk "if" "" t.pos [c.tree, yes, no])
      if isTk delim "end" then
        advance
        if !c.succeeded then return .invalid t.pos
        return .ok (.mk "if" "" t.pos [c.tree, yes])
      expected delim "end, else or elseif"
      skipThrough n "end" true
      return .invalid t.pos
end

-- A structural recursion bound, not a user-visible nesting limit. Dispatch
-- to a statement/expression or to a delimiter owner can precede consumption.
def parse (tokens : List Tok) : Node × List Diag :=
  let n := 4 * (tokens.length + 1) + 4
  let (root, s) := (topBlock n (stmt n) n).run ⟨tokens, []⟩
  (root, s.revDiags.reverse)

end Hush.Parse
