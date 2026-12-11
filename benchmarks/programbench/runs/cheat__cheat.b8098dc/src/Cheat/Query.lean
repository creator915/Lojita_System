import Cheat.Types
import Cheat.Regex
import Cheat.Pattern
import LojitaCtx.CharClass
namespace Cheat.Query
open Cheat.Types

/-- Split out exactly the padding-bearing (tab-terminated) cells. Width is in
    code points as in text/tabwriter, not UTF-8 bytes or terminal glyphs. -/
private def cellWidths : List String → List Nat
  | [] | [_] => []
  | x :: y :: xs => x.length :: cellWidths (y :: xs)

private def maxCols : List Nat → List Nat → List Nat
  | [], _ => []
  | ws, [] => ws
  | n :: ns, k :: ks => max n k :: maxCols ns ks

private def runningWidths (ws : List (List Nat)) : List (List Nat) :=
  (ws.foldl (fun (acc : List (List Nat)) w => maxCols w (acc.headD []) :: acc) []).reverse

private def padded : List String → List Nat → String
  | s :: more, w :: ws =>
    s ++ String.ofList (List.replicate (w+1-s.length) ' ') ++ padded more ws
  | xs, _ => String.join xs

private def tableBlock (raw : String) : String :=
  let rows := (raw.splitOn "\n").map (·.splitOn "\t")
  let widths := rows.map cellWidths
  let spans := List.zipWith maxCols (runningWidths widths) (runningWidths widths.reverse).reverse
  "\n".intercalate (List.zipWith padded rows spans)

def table (raw : String) : String :=
  "\n".intercalate (((raw.replace "\x0b" "\t").splitOn "\x0c").map tableBlock)

def space (c : Char) := LojitaCtx.CharClass.space c || c.toNat == 0x85 ||
  c.toNat == 0x2028 || c.toNat == 0x2029

def stripSpace (s : String) : String :=
  String.ofList (((s.toList.dropWhile space).reverse.dropWhile space).reverse)

def allowed (o : Opts) (s : Sheet) : Bool :=
  o.tag.isEmpty || (o.tag.splitOn ",").all (fun t => s.tags.contains (stripSpace t))

private def rank (cfg : Config) (s : Sheet) : Nat :=
  cfg.paths.findIdx (fun p => p.name == s.origin.name && p.path == s.origin.path)

private def order (cfg : Config) (byTitle : Bool) (ss : List Sheet) : List Sheet :=
  let indexed := ss.map (fun s => (rank cfg s, s))
  let sorted := indexed.mergeSort (fun a b =>
    if byTitle then a.2.title < b.2.title || (a.2.title == b.2.title && a.1 ≤ b.1)
    else a.1 < b.1 || (a.1 == b.1 && a.2.title ≤ b.2.title))
  sorted.map Prod.snd

private def badPattern (pat reason : String) := failMsg ("failed to compile regexp: " ++ pat ++ ", " ++ reason)

def listSheets (cfg : Config) (o : Opts) (sheets : List Sheet) : Reply := Id.run do
  let pat := "(?i)" ++ o.args.headD ""
  let .ok m := Cheat.Pattern.build pat | match Cheat.Pattern.build pat with
    | .error reason => return badPattern pat reason
    | _ => return {code := 1}
  let found := order cfg true (sheets.filter fun s =>
    allowed o s && (o.args.isEmpty || Cheat.Regex.isMatch m s.title))
  if found.isEmpty then return {code := 2}
  let heading := if o.brief then "title:\ttags:" else "title:\tfile:\ttags:"
  let rows := found.map (fun s => (if o.brief then s.title else s.title ++ "\t" ++ s.file) ++
    "\t" ++ ",".intercalate s.tags)
  return okMsg (table ("\n".intercalate (heading :: rows) ++ "\n"))

def allTags (sheets : List Sheet) : Reply :=
  let tags := (sheets.flatMap Sheet.tags).eraseDups.mergeSort
  okMsg (String.join (tags.map (· ++ "\n")))

abbrev Painter := Sheet → String → String

private def caption (o : Opts) (cfg : Config) (s : Sheet) :=
  let path := "(" ++ s.origin.name ++ ")"
  let loc := if cfg.colorize || o.colorize then "\x1b[2m" ++ path ++ "\x1b[0m" else path
  s.title ++ " " ++ loc

private def sectionText (cfg : Config) (o : Opts) (s : Sheet) (paint : Painter) (body : String) : String :=
  caption o cfg s ++ "\n\t" ++ (stripSpace (paint s body)).replace "\n" "\n\t"

def search (cfg : Config) (o : Opts) (sheets : List Sheet) (paint : Painter) : Reply :=
  let pat := (if o.regex then "" else "(?i)") ++ o.search
  match Cheat.Pattern.build pat with
  | .error reason => badPattern pat reason
  | .ok m =>
    let ss := order cfg false (sheets.filter fun s => allowed o s && o.args.head?.all (· == s.title))
    let result := ss.filterMap fun s =>
      let found := "\n\n".intercalate ((s.body.splitOn "\n\n").filter (Cheat.Regex.isMatch m))
      if found.isEmpty then none else some (sectionText cfg o s paint found)
    okMsg (stripSpace ("\n\n".intercalate result))

def view (cfg : Config) (o : Opts) (sheets : List Sheet) (paint : Painter) : Reply :=
  let title := o.args.headD ""
  let ss := order cfg false (sheets.filter fun s => s.title == title && allowed o s)
  if o.all then
    okMsg ("\n".intercalate (ss.map fun s => sectionText cfg o s paint s.body ++ "\n"))
  else
    match ss.getLast? with
    | some s => okMsg (paint s s.body)
    | none => {out := "No cheatsheet found for '" ++ title ++ "'.\n", code := 2}

end Cheat.Query
