import Yj.Types
import Yj.Numeric
import Yj.HclLex
import Yj.HclTree
namespace Yj.Hcl

open Yj.Types Yj.HclLex Yj.HclTree

abbrev Parser := StateT (List Tok) (Except String)

def atPos (p : Pos) (msg : String) := "At " ++ p.showPos ++ ": " ++ msg

def peekTok (json : Bool) : Parser Tok := do
  let t := (← get).head?.getD (eofTok {})
  if !t.err.isEmpty then throw (if json then t.pos.showPos ++ ": " ++ t.err else atPos t.pos t.err)
  return t

def popTok (json : Bool) : Parser Tok := do
  let t ← peekTok json
  if t.kind != "EOF" then modify (·.drop 1)
  return t

def intMagnitude (base : Nat) (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else cs.foldlM (fun a c => do
    let d ← hexVal c
    if d >= base then none else some (a*base + d)) 0

-- At decimal order 308, overflow starts at the midpoint between max finite
-- and 2^1024. Compare significand strings instead of expanding 10^exponent.
def overflowMantissa : String := toString ((2^1024 - 2^970 : Nat))

def numberVal (json : Bool) (t : Tok) : Except String Val := do
  let (sg,us) := signPart t.raw.toList
  let neg := sg.head? == some '-'
  let signText := if neg then "-" else ""
  let err := fun msg => if json then t.pos.showPos ++ ": " ++ msg else atPos t.pos msg
  let strconv := fun (which why : String) =>
    "strconv.Parse" ++ which ++ ": parsing " ++ jsonQuote t.raw ++ ": " ++ why
  if t.kind == "FLOAT" then
    let (mant,ex) := spanChars (fun c => c != 'E' && c != 'e') us
    let (_,eds) := signPart (ex.drop 1)
    if (!ex.isEmpty && eds.isEmpty) || !(mant.any Char.isDigit) then
      throw (strconv "Float" "invalid syntax")
    if json && (mant.head? == some '.' || mant.getLast? == some '.') then
      throw (err "illegal floating-point number")
    let some repr := Yj.Numeric.round64 t.raw | throw (strconv "Float" "value out of range")
    return .float repr
  let (base,ds) := match us with
    | '0'::x::more =>
      if !json && (x == 'x' || x == 'X') then (16,more)
      else (if json then 10 else 8,us)
    | _ => (10,us)
  let some n := intMagnitude base ds
    | throw (err (if base == 8 then "illegal octal number" else "illegal number"))
  if n > (if neg then 9223372036854775808 else 9223372036854775807) then
    throw (strconv "Int" "value out of range")
  return .int (if n == 0 then "0" else signText ++ toString n)

def tokenAtom (json : Bool) (t : Tok) : Parser Val := do
  match t.kind with
  | "NUMBER" | "FLOAT" =>
    match numberVal json t with
    | .ok v => return v
    | .error e => throw e
  | "BOOL" => return .bool (t.val == "true")
  | "STRING" | "HEREDOC" => return .str t.val
  | "NULL" => return .null
  | _ => throw (if json then "Unknown token: " ++ t.display else atPos t.pos ("Unknown token: " ++ t.display))

def keyError (t : Tok) : String :=
  atPos t.pos ("expected: IDENT | STRING | ASSIGN | LBRACE got: " ++ t.kind)

-- Reads the remaining labels as well as the opening brace or assignment.
def keyTail : Nat → List String → Parser (List String × Bool)
  | 0, _ => throw "nesting too deep"
  | f+1, rev => do
    let t ← popTok false
    match t.kind with
    | "IDENT" | "STRING" => keyTail f (t.val::rev)
    | "ASSIGN" =>
      if rev.length > 1 then throw (atPos t.pos "nested object expected: LBRACE got: ASSIGN")
      return (rev.reverse,false)
    | "LBRACE" => return (rev.reverse,true)
    | "EOF" =>
      throw (atPos { t.pos with col := t.pos.col+1 } ("key '" ++ rev.head?.getD "" ++ "' expected start of object ('{') or assignment ('=')"))
    | _ => throw (keyError t)

mutual
  def nativeValue : Nat → Parser Term
    | 0 => throw "nesting too deep"
    | f+1 => do
      let t ← popTok false
      match t.kind with
      | "LBRACE" => nativeFields f false []
      | "LBRACK" => nativeList f []
      | _ => return .atom (← tokenAtom false t)

  def nativeList : Nat → List Term → Parser Term
    | 0, _ => throw "nesting too deep"
    | f+1, rev => do
      let t ← peekTok false
      match t.kind with
      | "RBRACK" => let _ ← popTok false; return .list rev.reverse
      | "LBRACK" | "LBRACE" | "NUMBER" | "FLOAT" | "HEREDOC" | "STRING" | "BOOL" =>
        let v ← nativeValue f
        let sep ← popTok false
        if sep.kind == "RBRACK" then return .list ((v::rev).reverse)
        if sep.kind != "COMMA" then
          throw (atPos sep.pos ("error parsing list, expected comma or list end, got: " ++ sep.kind))
        nativeList f (v::rev)
      | _ => throw (atPos t.pos ("unexpected token while parsing list: " ++ t.kind))

  def nativeFields : Nat → Bool → Fields → Parser Term
    | 0, _, _ => throw "nesting too deep"
    | f+1, top, rev => do
      let t ← popTok false
      match t.kind with
      | "EOF" =>
        if top then return .body rev.reverse else
          throw (atPos { t.pos with col := t.pos.col+1 } "object expected closing RBRACE got: EOF")
      | "RBRACE" =>
        if top then throw (keyError t) else return .body rev.reverse
      | "IDENT" | "STRING" =>
        let (path,brace) ← keyTail f [t.val]
        if !brace then
          let next ← peekTok false
          if next.kind == "EOF" || next.kind == "RBRACE" then
            -- No value was produced. The value reader has consumed its
            -- terminator, including a closing brace if one was present.
            let _ ← popTok false
            let tail ← peekTok false
            if tail.kind == "EOF" then
              if top then return .body rev.reverse
              throw (atPos tail.pos "object expected closing RBRACE got: EOF")
            return ← nativeFields f top rev
        let v ← if brace then nativeFields f false [] else nativeValue f
        if (← peekTok false).kind == "COMMA" then let _ ← popTok false
        nativeFields f top ((path,v)::rev)
      | "LBRACE" | "ASSIGN" => throw (atPos t.pos ("expected: IDENT | STRING got: " ++ t.kind))
      | _ => throw (keyError t)
end

-- HCL's JSON syntax is not encoding/json. Inside a list the tokenizer
-- consumes '[' and commas as separators, and the first ']' ends the list.
-- The object reader stops after the first non-comma separator. Retaining
-- these token boundaries matters even for JSON produced from a valid AST.
def jsonKeys : Nat → List String → Parser (Option (List String))
  | 0, _ => throw "nesting too deep"
  | n+1, ks => do
    let t ← popTok true
    match t.kind with
    | "EOF" | "RBRACE" => return none
    | "STRING" => jsonKeys n (t.val :: ks)
    | "COLON" =>
      if ks.isEmpty then throw "expected: STRING got: COLON"
      return some ks.reverse
    | _ => throw ("expected: STRING got: " ++ t.kind)

mutual
  def jsonValue (verbatim : Bool) : Nat → Parser Val
    | 0 => throw "nesting too deep"
    | f+1 => do
      let t ← popTok true
      match t.kind with
      | "LBRACE" => jsonFields verbatim f []
      | "LBRACK" => jsonList verbatim f []
      | "NUMBER" | "FLOAT" =>
        if verbatim then return .int t.raw
        tokenAtom true t
      | "BOOL" | "STRING" | "NULL" => tokenAtom true t
      | _ => throw ("Expected object value, got unknown token: " ++ t.display)

  def jsonFields (verbatim : Bool) : Nat → List (String × Val) → Parser Val
    | 0, _ => throw "nesting too deep"
    | f+1, rev => do
      let some (k :: sub) ← jsonKeys (f+1) [] | return .obj rev.reverse
      let t ← peekTok true
      if t.kind == "EOF" || t.kind == "RBRACE" then
        let _ ← popTok true
        return .obj rev.reverse
      let v ← jsonValue verbatim f
      let v := sub.foldr (fun lab rest => Val.obj [(lab,rest)]) v
      let rev := (k,v)::rev
      let punct ← popTok true
      if punct.kind == "COMMA" then jsonFields verbatim f rev else return .obj rev.reverse

  def jsonList (verbatim : Bool) : Nat → List Val → Parser Val
    | 0, _ => throw "nesting too deep"
    | f+1, rev => do
      let t ← peekTok true
      match t.kind with
      | "RBRACK" => let _ ← popTok true; return .arr rev.reverse
      | "COMMA" | "LBRACK" | "BOOL" => let _ ← popTok true; jsonList verbatim f rev
      | "LBRACE" | "NUMBER" | "FLOAT" | "STRING" =>
        let v ← jsonValue verbatim f
        jsonList verbatim f (v::rev)
      | _ => throw ("unexpected token while parsing list: " ++ t.kind)
end

def parseInput (opts : Opts) (s : String) : Except String Val := do
  let raw := s.toList
  let cs := raw
  let json := (cs.dropWhile Char.isWhitespace).head? == some '{'
  let tokens := tokenize json cs
  let fuel := tokens.length*3 + 8
  if json then
    -- The HCL-JSON reader returns as soon as its root object closes.
    let (v,_) ← (jsonValue false fuel).run tokens
    let root ← lowerJson opts fuel v
    decode fuel root.node
  else
    let (root,_) ← (nativeFields fuel true []).run tokens
    decode fuel root

def parse (opts : Opts) (s : String) : Except String Val :=
  (parseInput opts s).mapError ("Error parsing HCL: " ++ ·)

def write (opts : Opts) (v : Val) : Except String String :=
  let run : Except String String := do
    if let .obj _ := v then
      let toks := tokenize true (renderJson { opts with i := false } v).toList
      let (parsed,_) ← (jsonValue true (3*toks.length+8)).run toks
      writeObject opts parsed
    else writeObject opts v
  run.mapError ("Error writing HCL: " ++ ·)

end Yj.Hcl
