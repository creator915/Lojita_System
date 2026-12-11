import Chrom.Types
import Chrom.Markup
import Chrom.Regex
import Chrom.Style
namespace Chrom.UserLexer
open Chrom.Types Chrom.Markup Chrom.Regex

structure Rule where
  state : String := ""
  raw : String := ""
  regex : Pattern := .empty
  groupCount : Nat := 0
  bygroups : Bool := false
  kinds : List String := []
  push : Option String := none
  pop : Nat := 0
  incl : Option String := none
  deriving Inhabited

structure Lexer where
  name : String := ""
  rules : List Rule := []
  deriving Inhabited

def errorPrefix (lx path : String) := lx ++ ": failed to compile rules: " ++ path ++ ": "

def compile (path xml : String) : Except String Lexer := do
  let es := tokenize xml
  unless es.any (fun e => e.ty == "start" && e.name == "config") do throw "could not find <config> element"
  let mut flags : Flags := {}
  let mut name := ""
  let mut key := ""
  for e in es do
    if e.ty == "start" then key := e.name
    if e.ty == "end" then key := ""
    if e.ty == "text" then
      if key == "name" && name.isEmpty then name := e.name
      if key == "case_insensitive" then flags := {flags with insensitive:=e.name == "true"}
      if key == "dot_all" then flags := {flags with dotAll:=e.name == "true"}
      if key == "not_multiline" then flags := {flags with multiline:=e.name != "true"}
  let mut states : List String := []
  let mut state := ""
  let mut rule : Option Rule := none
  let mut rules : List Rule := []
  for e in es do
    if e.ty == "bad" then throw (errorPrefix name path ++ e.name)
    if e.ty == "start" then
      let atKey := fun k => (e.attr.lookup k).getD ""
      if e.name == "state" then
        state := atKey "name"
        states := state :: states
      else if e.name == "rule" then
        let raw := atKey "pattern"
        let (regex,cnt) ← match parse raw flags with
          | .ok v => pure v
          | .error msg =>
            let no := (rules.filter (fun r => r.state == state)).length
            throw ("failed to compile rule " ++ state ++ "." ++ toString no ++ ": error parsing regexp: " ++
              msg ++ " in \x60\\G(?m)(?:" ++ raw ++ ")\x60")
        rule := some {state,raw,regex,groupCount:=cnt}
      else if let some r := rule then
        match e.name with
        | "bygroups" | "bygroupsnames" => rule := some {r with bygroups:=true}
        | "token" =>
          let token := atKey "type"
          let some k := Chrom.Style.canonical token | throw (errorPrefix name path ++ token ++ " does not belong to TokenType values")
          rule := some {r with kinds := r.kinds ++ [k]}
        | "push" => rule := some {r with push:=some (atKey "state")}
        | "pop" => rule := some {r with pop:=(atKey "depth").toNat?.getD 0}
        | "include" => rule := some {r with incl:=some (atKey "state")}
        | "mutators" | "combined" | "default" => pure ()
        | _ => throw (errorPrefix name path ++ "unknown emitter \"" ++ e.name ++ "\": not serialisable")
    if e.ty == "end" && e.name == "rule" then
      if let some r := rule then rules := r :: rules
      rule := none
  if !states.contains "root" then throw "no \"root\" state"
  for r in rules.reverse do
    if let some inc := r.incl then
      unless states.contains inc do throw ("invalid include state \"" ++ inc ++ "\"")
  return {name,rules:=rules.reverse}

def inState (rules : List Rule) (state : String) (d : Nat := 8) : List Rule :=
  let rs := rules.filter (fun r => r.state == state)
  match d with
  | 0 => rs.filter (fun r => r.incl.isNone)
  | n+1 => rs.flatMap (fun r => match r.incl with
    | none => [r]
    | some i => if i == state then [] else inState rules i n)

def slice (a : Array Char) (lo hi : Nat) := String.ofList ((a.extract lo hi).toList)

def tokenizeWith (lx : Lexer) (src : String) : Except String (List Tok) := go (a.size*4+16) a 0 ["root"] [] where
  a := src.toList.toArray
  go : Nat → Array Char → Nat → List String → List Tok → Except String (List Tok)
    | 0, _, _, _, rev => .ok rev.reverse
    | fuel+1, cs, pos, stack, rev => do
      let state := stack.head?.getD "root"
      if pos ≥ cs.size then return rev.reverse
      let found := (inState lx.rules state).findSome? (fun r => ((matchRE cs r.regex {pos}).head?).bind fun m =>
        if m.pos == pos && r.push.isNone && r.pop == 0 then none else some (r,m))
      match found with
      | none =>
        let next := if cs[pos]? == some '\n' then ["root"] else stack
        go fuel cs (pos+1) next (⟨"Error",slice cs pos (pos+1)⟩::rev)
      | some (r,m) =>
        if r.bygroups && r.groupCount != r.kinds.length then
          throw (lx.name ++ ": " ++ state ++ ": " ++ r.raw ++ ": number of groups " ++ toString r.groupCount ++
            " does not match number of emitters " ++ toString r.kinds.length)
        let produced := if r.bygroups then r.kinds.zipIdx.filterMap (fun (k,i) =>
            (m.captures.lookup (i+1)).map fun (s,e) => Tok.mk k (slice cs s e))
          else r.kinds.map fun k => Tok.mk k (slice cs pos m.pos)
        let stack := stack.drop r.pop
        let next := match r.push with | none => stack | some s => (if s.isEmpty then state else s)::stack
        go fuel cs m.pos next (produced.reverse ++ rev)

def lex (path xml src : String) := (compile path xml).bind (tokenizeWith · src)

end Chrom.UserLexer
