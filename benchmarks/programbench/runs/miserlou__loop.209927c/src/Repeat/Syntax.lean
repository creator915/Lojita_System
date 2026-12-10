import Repeat.Types
import Repeat.Raw
import Repeat.Expansion
namespace Repeat.Syntax

open Repeat.Types Repeat.Raw

abbrev Tokens := List Token
abbrev Result := Except String (Cmd × Tokens)

def here : Tokens → Token
  | [] => ⟨.eof, 1⟩
  | t :: _ => t

def skipLines (ts : Tokens) : Tokens :=
  ts.dropWhile fun t => t.kind == .nl

def atWord (s : String) (ts : Tokens) : Bool :=
  match (here ts).kind with
  | .word w => folded w == s
  | _ => false

def endsList (ts : Tokens) : Bool :=
  match (here ts).kind with
  | .eof | .sym ")" | .sym ";;" => true
  | .word w => ["then", "elif", "else", "fi", "do", "done", "esac", "}"].contains (folded w)
  | _ => false

def label (k : Kind) : String :=
  match k with
  | .eof => "end of file"
  | .nl => "newline"
  | .word w =>
    let v := folded w
    if ["then", "elif", "else", "fi", "do", "done", "esac", "}", "!"].contains v then "\"" ++ v ++ "\""
    else "word"
  | .sym s | .redir _ s => "\"" ++ s ++ "\""

def unexpected (ts : Tokens) (expecting : String := "") : String :=
  let t := here ts
  diagnostic t.line (label t.kind ++ " unexpected" ++
    (if expecting == "" then "" else " (expecting \"" ++ expecting ++ "\")"))

def requireWord (s : String) (ts : Tokens) : Except String Tokens :=
  if atWord s ts then .ok (ts.drop 1) else .error (unexpected ts s)

def fragment (fd : Nat) (op : String) (_line : Nat) (arg : String) : Except String Redir :=
  .ok ⟨fd, op, arg⟩

def simpleAux (as : List String) (rs : List Redir) : Tokens → Result
  | ⟨.word s, _⟩ :: ts => simpleAux (s :: as) rs ts
  | ⟨.redir fd op, l⟩ :: ts => do
    match ts with
    | ⟨.word target, _⟩ :: rest =>
      let r ← fragment fd op l target
      simpleAux as (r :: rs) rest
    | _ => .error (unexpected ts)
  | ts => .ok (.simple as.reverse rs.reverse, ts)

def scopeRedirs (body : Cmd) (rs : List Redir) : Cmd :=
  if rs.isEmpty then body else .redirected rs body

def postRedirs (body : Cmd) (rs : List Redir) : Tokens → Result
  | ⟨.redir fd op, l⟩ :: ts => do
    match ts with
    | ⟨.word target, _⟩ :: rest =>
      let r ← fragment fd op l target
      postRedirs body (r :: rs) rest
    | _ => .error (unexpected ts)
  | ts => .ok (scopeRedirs body rs.reverse, ts)

-- Level order: list < and/or < pipeline < command. Fuel is derived from
-- the token count (a descent without consuming a token is bounded by the
-- number of levels); it is not a limit on the user's nesting depth.
def tokenWords : Tokens → List String × Tokens
  | ⟨.word w,_⟩::ts => let (ws,r) := tokenWords ts; (w::ws,r)
  | ts => ([],ts)

def casePatterns : Tokens → Except String (List String × Tokens)
  | ⟨.word w,_⟩::⟨.sym "|",_⟩::ts => do
    let (ws,r) ← casePatterns ts
    return (w::ws,r)
  | ⟨.word w,_⟩::⟨.sym ")",_⟩::ts => .ok ([w],ts)
  | _::ts => .error (unexpected ts ")")
  | [] => .error (unexpected [] ")")

def shellVar (w : String) : Bool :=
  match w.toList with | c::cs => nameHead c && cs.all nameTail | _ => false

mutual
  def listCmd : Nat → Tokens → Result
    | 0, ts => .error (unexpected ts)
    | n+1, ts => do
      let (a, rest) ← logicCmd n (skipLines ts)
      seqTail n a rest

  def seqTail : Nat → Cmd → Tokens → Result
    | 0, _, ts => .error (unexpected ts)
    | n+1, a, ts => do
      let k := (here ts).kind
      if k == .nl || k == .sym ";" || k == .sym "&" then
        let a := if k == .sym "&" then Cmd.background a else a
        let rest := skipLines (ts.drop 1)
        if endsList rest then return (a, rest)
        let (b, rs) ← logicCmd n rest
        seqTail n (.seq a b) rs
      else return (a, ts)

  def logicCmd : Nat → Tokens → Result
    | 0, ts => .error (unexpected ts)
    | n+1, ts => do
      let (a, rest) ← pipelineCmd n ts
      logicTail n a rest

  def logicTail : Nat → Cmd → Tokens → Result
    | 0, _, ts => .error (unexpected ts)
    | n+1, a, ts => do
      let k := (here ts).kind
      if k == .sym "&&" || k == .sym "||" then
        let (b, rest) ← pipelineCmd n (skipLines (ts.drop 1))
        logicTail n (if k == .sym "&&" then .andThen a b else .orElse a b) rest
      else return (a, ts)

  def pipelineCmd : Nat → Tokens → Result
    | 0, ts => .error (unexpected ts)
    | n+1, ts => do
      let negated := atWord "!" ts
      let start := if negated then skipLines (ts.drop 1) else ts
      let (a, rest) ← commandCmd n start
      let (b, rs) ← pipeTail n a rest
      return ((if negated then .neg b else b), rs)

  def pipeTail : Nat → Cmd → Tokens → Result
    | 0, _, ts => .error (unexpected ts)
    | n+1, a, ts => do
      if (here ts).kind == .sym "|" then
        let (b, rest) ← commandCmd n (skipLines (ts.drop 1))
        pipeTail n (.pipe a b) rest
      else return (a, ts)

  def commandCmd : Nat → Tokens → Result
    | 0, ts => .error (unexpected ts)
    | n+1, ts => do
      if atWord "if" ts then
        let (a, rest) ← ifBody n (ts.drop 1)
        postRedirs a [] rest
      else if atWord "for" ts then
        let ⟨.word name,l⟩ :: afterName := ts.drop 1 | .error (unexpected (ts.drop 1))
        if !shellVar name then throw (diagnostic l "Bad for loop variable")
        let header := skipLines afterName
        let (words, rest) := if atWord "in" header then
            let (ws,r) := tokenWords (header.drop 1)
            (some ws,r)
          else (none,header)
        let bodyStart := if (here rest).kind == .sym ";" then skipLines (rest.drop 1) else skipLines rest
        let r ← requireWord "do" bodyStart
        let (b, rs) ← listCmd n r
        let endTs ← requireWord "done" rs
        postRedirs (.forIn name words b) [] endTs
      else if atWord "while" ts || atWord "until" ts then
        let (c, rest) ← listCmd n (ts.drop 1)
        let r ← requireWord "do" rest
        let (b, rs) ← listCmd n r
        let endTs ← requireWord "done" rs
        postRedirs (.whileDo (atWord "until" ts) c b) [] endTs
      else if atWord "case" ts then
        let ⟨.word w,_⟩ :: tail := ts.drop 1 | .error (unexpected (ts.drop 1))
        let r ← requireWord "in" (skipLines tail)
        let (cs, rest) ← caseBody n (skipLines r)
        postRedirs (.caseOf w cs) [] rest
      else if (here (ts.drop 1)).kind == .sym "(" && (here (ts.drop 2)).kind == .sym ")" then
        let .word name := (here ts).kind | .error (unexpected ts)
        let (b,rs) ← commandCmd n (skipLines (ts.drop 3))
        return (.declareFn name b,rs)
      else if atWord "{" ts then
        let (a, rest) ← listCmd n (ts.drop 1)
        let rs ← requireWord "}" rest
        postRedirs a [] rs
      else if (here ts).kind == .sym "(" then
        let (a, rest) ← listCmd n (ts.drop 1)
        if (here rest).kind != .sym ")" then .error (unexpected rest ")")
        else postRedirs (.group a) [] (rest.drop 1)
      else if endsList ts || atWord "!" ts then .error (unexpected ts)
      else
        match (here ts).kind with
        | .word _ | .redir _ _ => simpleAux [] [] ts
        | _ => .error (unexpected ts)

  def caseBody : Nat → Tokens → Except String (List (List String × Cmd) × Tokens)
    | 0, ts => .error (unexpected ts)
    | n+1, ts => do
      if atWord "esac" ts then return ([],ts.drop 1)
      let ts := if (here ts).kind == .sym "(" then ts.drop 1 else ts
      let (pats, r) ← casePatterns ts
      let rs := skipLines r
      let (body,rest) ← if endsList rs then pure (.skip,rs) else listCmd n rs
      if atWord "esac" rest then return ([(pats,body)],rest.drop 1)
      if (here rest).kind != .sym ";;" then throw (unexpected rest ";;")
      let (other,tail) ← caseBody n (skipLines (rest.drop 1))
      return ((pats,body)::other,tail)

  -- Also handles elif without consuming a second fi.
  def ifBody : Nat → Tokens → Result
    | 0, ts => .error (unexpected ts)
    | n+1, ts => do
      let (c, rest) ← listCmd n ts
      let afterThen ← requireWord "then" rest
      let (yes, afterYes) ← listCmd n afterThen
      if atWord "elif" afterYes then
        let (no, rs) ← ifBody n (afterYes.drop 1)
        return (.branch c yes no, rs)
      else if atWord "else" afterYes then
        let (no, r) ← listCmd n (afterYes.drop 1)
        let rs ← requireWord "fi" r
        return (.branch c yes no, rs)
      else
        let rs ← requireWord "fi" afterYes
        return (.branch c yes .skip, rs)
end

def parse (s : String) : Except String Cmd := do
  let tokens ← tokenize s
  let ts := skipLines tokens
  if (here ts).kind == .eof then return .skip
  let (cmd, rs) ← listCmd (8 * ts.length + 8) ts
  if (here rs).kind == .eof then return cmd
  else .error (unexpected rs)

def expandChecked (env : Env) (status : Nat) (word : String) : Except String (List String) :=
  Repeat.Expansion.expandChecked env status word

-- No field splitting; useful for an assignment RHS or a redirection path.
def expandScalar (env : Env) (status : Nat) (word : String) : Except String String :=
  Repeat.Expansion.expandScalar env status word

def expand (env : Env) (status : Nat) (word : String) : List String :=
  (expandChecked env status word).toOption.getD []

end Repeat.Syntax
