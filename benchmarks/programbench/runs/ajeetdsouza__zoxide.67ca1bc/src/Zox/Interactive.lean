import Zox.Types
import Zox.Storage
import Zox.Search
import Zox.SearchRank
import Zox.Modify
import Zox.Picker
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
namespace Zox.Interactive
open LojitaCtx.Posix LojitaCtx.Oracle Zox.Types Zox.Storage

private def records (text : String) := (text.splitOn (String.singleton (Char.ofNat 0))).dropLast

private def fields (record : String) : String × String :=
  let parts := record.splitOn "\t"
  (parts.headD "", String.intercalate "\t" (parts.drop 1))

private def query (ctx : Context) (c : Call) (db : Db) : Sys Reply := do
  let some exe ← Zox.Picker.findFzf ctx | Zox.Search.run ctx c db
  let found ← Zox.Search.choices ctx c db
  let rows := records found.out
  let outcome ← Zox.Picker.pick ctx exe rows
  let r := match outcome with
    | .error e => fail e
    | .ok none => if rows.isEmpty then fail "no match found" else {code := 130}
    | .ok (some s) =>
      let (rank,path) := fields s
      {out := (if c.has "score" then rank ++ " " else "") ++ path ++ "\n"}
  return {r with save := found.save}

private def repeatMachine {I S A : Type} (initial : I)
    (round : I → PosixMachine CoreCaps S (I ⊕ A)) : PosixMachine CoreCaps (I × S) A :=
  ⟨(initial,(round initial).init), fun (i,s) => (round i).step s >>= fun
    | .inl s' => pure (.inl (i,s'))
    | .inr (.inl j) => pure (.inl (j,(round j).init))
    | .inr (.inr a) => pure (.inr a)⟩

private def change (ctx : Context) (dir key path : String) :=
  (loadDb dir).bind fun current => PosixMachine.doneOr (A := Db ⊕ Reply) <| match current with
    | .error e => .inl (.inr (fail e))
    | .ok current =>
      let verb := match key with
        | "ctrl-d" | "ctrl-x" => "delete"
        | "ctrl-a" | "ctrl-w" | "+" => "increment"
        | "ctrl-s" | "-" => "decrement"
        | _ => "reload"
      let args := if verb == "reload" then [verb] else [verb,path]
      .inr <| (PosixMachine.ofFree (Zox.Search.run ctx {cmd := "edit",args} current)).bind fun r =>
        PosixMachine.doneOr <| match r.save with
        | none => .inl (.inl current)
        | some updated => .inr <| (saveDb dir updated).map fun
          | .error e => .inr (fail e)
          | .ok () => .inl updated

-- Let fzf report the action key with a NUL-framed selection. Apply edits in
-- this process, not via a shell command constructed from a directory name.
private def editRound (ctx : Context) (dir exe : String) (db : Db) :=
  let rows := records (Zox.Search.editRows ctx.now db)
  (PosixMachine.ofFree (Zox.Picker.editPick ctx exe rows)).bind fun picked =>
    PosixMachine.doneOr (A := Db ⊕ Reply) <| match picked with
      | .error e => .inl (.inr (fail e))
      | .ok none => .inl (.inr {})
      | .ok (some (key,row)) =>
        if key.isEmpty || key == "enter" then .inl (.inr {})
        else .inr (change ctx dir key (fields row).2)

private def editor (ctx : Context) (dir exe : String) (db : Db) :=
  let rows := Zox.SearchRank.sorted ctx.now db
  (saveDb dir rows).bind fun saved => PosixMachine.doneOr (A := Reply) <| match saved with
    | .error e => .inl (fail e)
    | .ok () => .inr (repeatMachine rows (editRound ctx dir exe))

private def start (ctx : Context) (c : Call) (db : Db) : Sys (Reply ⊕ (String × String)) := do
  if c.cmd == "edit" && c.args.isEmpty then
    if let some fzf ← Zox.Picker.findFzf ctx then
      match dataDir ctx with
      | .ok dir => return .inr (dir,fzf)
      | .error e => return .inl (fail e)
  if c.cmd == "query" && c.has "interactive" then return .inl (← query ctx c db)
  if c.cmd == "query" || c.cmd == "edit" then return .inl (← Zox.Search.run ctx c db)
  return .inl (← Zox.Modify.run ctx c db)

def dispatch (ctx : Context) (c : Call) (db : Db) :=
  (PosixMachine.ofFree (start ctx c db)).bind fun r => PosixMachine.doneOr (A := Reply) <| match r with
    | .inl reply => .inl reply
    | .inr (dir,exe) => .inr (editor ctx dir exe db)

end Zox.Interactive
