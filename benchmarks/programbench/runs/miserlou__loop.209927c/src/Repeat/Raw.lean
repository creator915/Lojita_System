import LojitaCtx.Posix.Types
namespace Repeat.Raw

def diagnostic (line : Nat) (s : String) : String :=
  "sh: " ++ toString line ++ ": Syntax error: " ++ s ++ "\n"

def isBlank (c : Char) : Bool := c == ' ' || c == '\t'

def isMeta (c : Char) : Bool :=
  isBlank c || c == '\n' || c == '(' || c == ')' || c == ';' ||
    c == '|' || c == '&' || c == '<' || c == '>'

def nameHead (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c == '_'

def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def nameTail (c : Char) : Bool := nameHead c || digit c

inductive Frame where
  | single | double | param | arith | paren | subcmd | backtick
  deriving DecidableEq, Inhabited

structure Chunk where
  chars : List Char
  rest : List Char
  line : Nat
  deriving Inhabited

-- Single quotes in a default word inside an enclosing double quote are literal.
def underDouble (initial : Bool) : List Frame → Bool
  | [] => initial
  | .param :: fs => underDouble initial fs
  | .double :: _ => true
  | _ => false

def unclosed (line : Nat) : Frame → String
  | .single | .double => diagnostic line "Unterminated quoted string"
  | .param => diagnostic line "Missing '}'"
  | .subcmd => diagnostic line "end of file unexpected (expecting \")\")"
  | .backtick => diagnostic line "EOF in backquote substitution"
  | .arith | .paren => diagnostic line "Missing '))'"

-- A backslash-newline between the two characters of an operator or a
-- substitution opener is transparent; keep its physical spelling in words.
def skipJoins : List Char → Nat → Nat × List Char
  | '\\' :: '\n' :: cs, n => skipJoins cs (n+1)
  | cs, n => (n, cs)

def putJoins : Nat → List Char → List Char
  | 0, acc => acc
  | n+1, acc => putJoins n ('\n' :: '\\' :: acc)

-- Scan a shell word without interpreting it. In cut mode an already-open
-- parameter/arithmetic frame is consumed, excluding its closing delimiter.
def scanAux (cut initialDQ keepRaw : Bool) : Nat → List Frame → List Char → Nat → List Char →
    Except String Chunk
  | 0, _, _, line, _ => .error (diagnostic line "incomplete word")
  | _+1, fs, acc, line, [] =>
    match fs with
    | [] => .ok ⟨acc.reverse, [], line⟩
    | f :: _ => .error (unclosed line f)
  | n+1, fs, acc, line, c :: cs =>
    let next := line + (if c == '\n' then 1 else 0)
    let plain := fun _ : Unit => scanAux cut initialDQ keepRaw n fs (c :: acc) next cs
    let push := fun (f : Frame) => scanAux cut initialDQ keepRaw n (f :: fs) (c :: acc) next cs
    let close := fun (tail : List Frame) =>
      if cut && tail.isEmpty then .ok ⟨acc.reverse, cs, next⟩
      else scanAux cut initialDQ keepRaw n tail (c :: acc) next cs
    if keepRaw && fs.isEmpty && isMeta c then .ok ⟨acc.reverse, c :: cs, line⟩
    else if fs.head? == some .single then
      if c == '\'' then close (fs.drop 1) else plain ()
    else if c == '\\' then
      match cs with
      | [] => plain ()
      | '\n' :: rs => scanAux cut initialDQ keepRaw n fs
          (if keepRaw then '\n' :: c :: acc else acc) (line+1) rs
      | d :: rs => scanAux cut initialDQ keepRaw n fs (d :: c :: acc) line rs
    else if fs.head? == some .backtick then
      if c == '`' then close (fs.drop 1) else plain ()
    else if c == '$' then
      let (k, ds) := skipJoins cs 0
      let r := if keepRaw then putJoins k ('$' :: acc) else '$' :: acc
      match ds with
      | '(' :: es =>
        let (j, tail) := skipJoins es 0
        match tail with
        | '(' :: rs =>
          let r' := if keepRaw then putJoins j ('(' :: r) else '(' :: r
          scanAux cut initialDQ keepRaw n (.arith :: fs) ('(' :: r') (line+k+j) rs
        | _ => scanAux cut initialDQ keepRaw n (.subcmd :: fs) ('(' :: r) (line+k) es
      | '{' :: rs =>
        scanAux cut initialDQ keepRaw n (.param :: fs) ('{' :: r) (line+k) rs
      | _ => plain ()
    else if c == '`' then push .backtick
    else
      match fs with
      | .double :: more => if c == '"' then close more else plain ()
      | _ =>
        if c == '\'' && !underDouble initialDQ fs then push .single
        else if c == '"' then push .double
        else
          match fs with
          | .param :: more => if c == '}' then close more else plain ()
          | .arith :: more =>
            if c == '(' then push .paren
            else if c == ')' then
              let (k, ds) := skipJoins cs 0
              match ds with
              | ')' :: rs =>
                if cut && more.isEmpty then .ok ⟨acc.reverse, rs, line+k⟩
                else
                  let r := if keepRaw then putJoins k (')' :: acc) else ')' :: acc
                  scanAux cut initialDQ keepRaw n more (')' :: r) (line+k) rs
              | _ => .error (diagnostic line "Missing '))'")
            else plain ()
          | .paren :: more | .subcmd :: more =>
            if c == '(' then push .paren else if c == ')' then close more else plain ()
          | _ => plain ()

def chunk (fs : List Frame) (line : Nat) (cs : List Char) : Except String Chunk :=
  scanAux (!fs.isEmpty) false true (cs.length+1) fs [] line cs

inductive Kind where
  | word (s : String)
  | sym (s : String)
  | nl
  | redir (fd : Nat) (op : String)
  | eof
  deriving Repr, DecidableEq, Inhabited

structure Token where
  kind : Kind
  line : Nat
  deriving Repr, DecidableEq, Inhabited

def readOp (c : Char) (cs : List Char) : String × List Char :=
  match c, cs with
  | '>', '>' :: r => (">>", r)
  | '>', '&' :: r => (">&", r)
  | '>', '|' :: r => (">|", r)
  | '<', '&' :: r => ("<&", r)
  | '<', '>' :: r => ("<>", r)
  | '<', '<' :: '-' :: r => ("<<-", r)
  | '<', '<' :: r => ("<<", r)
  | '&', '&' :: r => ("&&", r)
  | '|', '|' :: r => ("||", r)
  | ';', ';' :: r => (";;", r)
  | _, _ => (String.singleton c, cs)

-- Only for recognition of reserved words and IO numbers, not their raw values.
def folded (s : String) : String := s.replace "\\\n" ""

-- Immediately after a redirection an unquoted number can itself be its
-- target (not a descriptor prefix for the following operator, as in 2>&1>f).
def needsTarget : List Token → Bool
  | ⟨.redir _ _, _⟩ :: _ => true
  | _ => false

def tokenizeAux : Nat → List Char → Nat → List Token → Except String (List Token)
  | 0, _, line, _ => .error (diagnostic line "incomplete token")
  | _+1, [], line, acc => .ok ((⟨.eof, line⟩ :: acc).reverse)
  | n+1, c :: cs, line, acc => do
    if isBlank c then tokenizeAux n cs line acc
    else if c == '\n' then tokenizeAux n cs (line+1) (⟨.nl, line⟩ :: acc)
    else if c == '#' then tokenizeAux n (cs.dropWhile (· != '\n')) line acc
    else if c == '\\' && cs.head? == some '\n' then
      tokenizeAux n (cs.drop 1) (line+1) acc
    else if isMeta c then
      let (joined, ds) := skipJoins cs 0
      let (op, rs) := readOp c ds
      let k : Kind := if c == '>' then .redir 1 op else if c == '<' then .redir 0 op else .sym op
      tokenizeAux n rs (line+joined) (⟨k, line⟩ :: acc)
    else
      let w ← scanAux false false true (n+2) [] [] line (c :: cs)
      let s := String.ofList w.chars
      match w.rest with
      | d :: ds =>
        if (d == '<' || d == '>') && !needsTarget acc then
          if let some fd := (folded s).toNat? then
            let (joined, es) := skipJoins ds 0
            let (op, rs) := readOp d es
            tokenizeAux n rs (w.line+joined) (⟨.redir fd op, w.line⟩ :: acc)
          else tokenizeAux n w.rest w.line (⟨.word s, line⟩ :: acc)
        else tokenizeAux n w.rest w.line (⟨.word s, line⟩ :: acc)
      | [] => tokenizeAux n [] w.line (⟨.word s, line⟩ :: acc)

def tokenize (s : String) : Except String (List Token) :=
  let cs := s.toList
  tokenizeAux (cs.length+1) cs 1 []

end Repeat.Raw
