import FdFind.CharSets
namespace FdFind.PatternInput
open FdFind.CharSets

abbrev Source := Array Char

def peek (a : Source) (i : Nat) := a[i]?
def atChar (a : Source) (i : Nat) (c : Char) : Bool := peek a i == some c

def scan (a : Source) (i : Nat) (p : Pred) : Nat :=
  go (a.size-i) i
where
  go : Nat → Nat → Nat
    | 0, j => j
    | n+1, j => if (peek a j).any p then go n (j+1) else j

def segment (a : Source) (i j : Nat) : String := String.ofList ((a.extract i j).toList)

-- Parser spans use scalar (not UTF-8 byte) offsets, with an exclusive end.
structure ParseError where
  first : Nat
  stop : Nat
  message : String
  related : Option (Nat × Nat) := none

abbrev Parsed := Except ParseError

def bad {α : Type} (first stop : Nat) (message : String) : Parsed α :=
  .error ⟨first,stop,message,none⟩

def alsoBad {α : Type} (first stop earlier earlierStop : Nat) (message : String) : Parsed α :=
  .error ⟨first,stop,message,some (earlier,earlierStop)⟩

def regexNote := "Note: You can use the '--fixed-strings' option to search for a literal string instead of a regular expression. Alternatively, you can also use the '--glob' option to match on a glob pattern.\n"

private def fill (n : Nat) (c : Char) := String.ofList (List.replicate n c)

private def markers (e : ParseError) (lo lineEnd : Nat) : String :=
  let clip := fun (a b : Nat) =>
    if a > lineEnd || max (a+1) b ≤ lo then none
    else some (max lo a, min (lineEnd+1) (max (a+1) b))
  let spans := (clip e.first e.stop).toList ++ (e.related.bind (fun (a,b) => clip a b)).toList
  let last := spans.foldl (fun x (_,b) => max x b) lo
  String.ofList ((List.range (last-lo)).map fun i =>
    if spans.any (fun (a,b) => a ≤ lo+i && lo+i < b) then '^' else ' ')

private def numbered (lines : List String) (e : ParseError) : String :=
  let digits := (toString lines.length).length
  let bar := fill 79 '~' ++ "\n"
  let (_,_,acc) := lines.foldl (fun (n,pos,rows) line =>
    let ln := toString n
    let row := fill (digits-ln.length) ' ' ++ ln ++ ": " ++ line ++ "\n"
    let endAt := pos+line.length
    let mark := markers e pos endAt
    let ann := if mark.isEmpty then "" else fill (digits+2) ' ' ++ mark ++ "\n"
    (n+1,endAt+1,(row ++ ann)::rows)) (1,0,[])
  bar ++ String.join acc.reverse ++ bar

def regexError (pat : String) (e : ParseError) : String :=
  let excerpt := if pat.toList.contains '\n' then numbered (pat.splitOn "\n") e else
    "    " ++ pat ++ "\n    " ++ markers e 0 pat.length ++ "\n"
  "[fd error]: regex parse error:\n" ++ excerpt ++ "error: " ++ e.message ++ "\n\n" ++ regexNote

end FdFind.PatternInput
