import LojitaCtx.Posix.Types
namespace Hush.Types

structure Pos where
  line : Nat := 0
  col : Nat := 0
  deriving BEq, Inhabited

def loc (p : Pos) : String := "line " ++ toString p.line ++ ", column " ++ toString p.col

structure Diag where
  pos : Pos
  msg : String
  deriving Inhabited

def diagnostic (file : String) (d : Diag) : String :=
  if d.pos.line == 0 then "Error: " ++ d.msg
  else "Error: " ++ file ++ " (" ++ loc d.pos ++ ") - " ++ d.msg

inductive Node where
  | mk (tag val : String) (pos : Pos) (kids : List Node)
  deriving Inhabited

def Node.tag : Node → String | .mk k _ _ _ => k
def Node.val : Node → String | .mk _ v _ _ => v
def Node.pos : Node → Pos | .mk _ _ p _ => p
def Node.kids : Node → List Node | .mk _ _ _ xs => xs
def Node.atN (n : Node) (i : Nat) := n.kids[i]?.getD default
def leaf (k v : String) (p : Pos) := Node.mk k v p []

-- Lexeme text is semantic (decoded str/byte, normalized int/float);
-- display is the oracle-style lexeme listing; raw preserves original spelling.
structure Tok where
  kind : String
  text : String
  pos : Pos
  display : String
  raw : String
  parts : List Node := []
  deriving Inhabited

def slashQuote (s : String) (q : Char := '"') : String :=
  String.join (s.toList.map fun c =>
    if c == q then "\\" ++ String.singleton c else
    match c with
    | '\n' => "\\n"
    | '\t' => "\\t"
    | '\r' => "\\r"
    | '\x00' => "\\0"
    | '\\' => "\\\\"
    | _ => String.singleton c)

def dq (s : String) := "\"" ++ slashQuote s ++ "\""

end Hush.Types
