import Zox.Types
import Zox.SearchRank
import Zox.SearchText
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Zox.Search
open Zox.Types LojitaCtx.Posix
open Zox.SearchRank Zox.SearchText

private def fzfMissing (d : Db) : Reply :=
  { fail "could not find fzf, is it installed?" with save := some d }

private def removeAt (a : Array Entry) (i : Nat) : Array Entry :=
  match a.back? with
  | none => a
  | some last => (a.setIfInBounds i last).pop

private structure Filter where
  words : List (List Char)
  base : Option (List String)
  except : Option String
  all : Bool
  list : Bool
  score : Bool
  follow : Bool
  records : Bool := false

private def filterFor (ctx : Context) (c : Call) : Filter :=
  { words := keywords c.args, base := (c.opt "base-dir").map components,
    except := c.opt "exclude", all := c.has "all", list := c.has "list",
    score := c.has "score", follow := ctx.var "_ZO_RESOLVE_SYMLINKS" != "1" }

private def eligible (f : Filter) (p : String) : Bool :=
  (match f.base with
   | none => true
   | some b => b.isPrefixOf (components p)) && matchPath f.words p

private def available (f : Filter) (p : String) : Sys Bool := do
  if f.all then return true
  if p.isEmpty || p.toList.contains (Char.ofNat 0) then return false
  let .ok st ← statPath p f.follow | return false
  return st.kind == .directory

private def resultLine (f : Filter) (now : Nat) (e : Entry) : String :=
  if f.records then scoreText (frecency now e) ++ "\t" ++ e.path ++ String.singleton (Char.ofNat 0)
  else if f.score then scoreText (frecency now e) ++ " " ++ e.path ++ "\n"
  else e.path ++ "\n"

private def finish (f : Filter) (a : Array Entry) (lines : List String)
    (skippedCurrent : Bool) : Reply :=
  if f.list then { out := String.join lines.reverse, save := some a.toList }
  else
    let msg := if skippedCurrent then "you are already in the only match" else "no match found"
    { fail msg with save := some a.toList }

-- Scan from the highest score down. Only entries reached by the scan can be
-- pruned, and removal moves the current last DB item into the freed slot.
private def scan (ctx : Context) (f : Filter) :
    Nat → Array Entry → List String → Bool → Sys Reply
  | 0, db, lines, skipped => pure (finish f db lines skipped)
  | i+1, db, lines, skipped =>
    match db[i]? with
    | none => pure (finish f db lines skipped)
    | some e =>
      if !eligible f e.path then scan ctx f i db lines skipped
      else if ctx.excluded e.path then scan ctx f i (removeAt db i) lines skipped
      else do
        let ok ← available f e.path
        if !ok then
          let next := if ctx.now - e.time > 90 * 86400 then removeAt db i else db
          scan ctx f i next lines skipped
        else if f.except == some e.path then scan ctx f i db lines true
        else
          let line := resultLine f ctx.now e
          if f.list then scan ctx f i db (line :: lines) skipped
          else pure { out := line, save := some db.toList }

private def query (ctx : Context) (c : Call) (db : Db) : Sys Reply :=
  let d := sorted ctx.now db
  if c.has "interactive" then pure (fzfMissing d)
  else scan ctx (filterFor ctx c) d.length d.toArray [] false

/-- NUL framing for fzf keeps spaces, tabs and newlines inside a path. -/
def choices (ctx : Context) (c : Call) (db : Db) : Sys Reply :=
  let d := sorted ctx.now db
  scan ctx {filterFor ctx c with list := true, records := true} d.length d.toArray [] false

def editRows (now : Nat) (db : Db) : String :=
  String.join <| db.reverse.map fun e =>
    scoreText (frecency now e) ++ "\t" ++ e.path ++ String.singleton (Char.ofNat 0)

private def adjustRank (p : String) (now : Nat) (inc : Bool) : Db → Db
  | [] => [{ path := p, rank := if inc then 1 else 0, time := now }]
  | e :: es =>
    if e.path == p then
      let r := if inc then e.rank + 1 else e.rank - 1
      { e with rank := if r > 0 then r else 0 } :: es
    else e :: adjustRank p now inc es

private def edit (ctx : Context) (c : Call) (db : Db) : Reply :=
  let reload := fun (d : Db) (write : Bool) =>
    { out := editRows ctx.now d, save := if write then some d else none : Reply }
  match c.args with
  | [] => fzfMissing (sorted ctx.now db)
  | ["reload"] => reload db false
  | ["increment", p] => reload (adjustRank p ctx.now true db) true
  | ["decrement", p] => reload (adjustRank p ctx.now false db) true
  | ["delete", p] =>
    match db.findIdx? (fun e => e.path == p) with
    | none => reload db false
    | some i => reload (removeAt db.toArray i).toList true
  | _ => fail "invalid edit arguments"

def run (ctx : Context) (c : Call) (db : Db) : Sys Reply :=
  if c.cmd == "edit" then pure (edit ctx c db) else query ctx c db

end Zox.Search
