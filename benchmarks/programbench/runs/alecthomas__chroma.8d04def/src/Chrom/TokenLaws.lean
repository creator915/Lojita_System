import Chrom.Types
namespace Chrom.TokenLaws
open Chrom.Types

def characters : List Tok → List Char
  | [] => []
  | t::ts => t.val.toList ++ characters ts

theorem characters_append (xs ys : List Tok) :
    characters (xs ++ ys) = characters xs ++ characters ys := by
  induction xs with
  | nil => rfl
  | cons t ts ih => simp [characters, ih, List.append_assoc]

private def push (acc : List Tok) (t : Tok) : List Tok :=
  if t.val.isEmpty then acc else
  match acc with
  | x :: xs => if x.kind == t.kind then {x with val := x.val ++ t.val} :: xs else t :: acc
  | [] => [t]

private theorem charsPush (acc : List Tok) (t : Tok) :
    characters (push acc t).reverse = characters acc.reverse ++ t.val.toList := by
  unfold push
  split
  next h =>
    have hz : t.val = "" := String.isEmpty_iff.mp h
    simp [hz]
  next =>
    cases acc with
    | nil => simp [characters]
    | cons x xs =>
      change characters ((if x.kind == t.kind then {x with val := x.val ++ t.val} :: xs else t :: x :: xs).reverse) = _
      split <;> simp [List.reverse_cons, characters_append, characters, List.append_assoc]

private theorem charsFold (ts acc : List Tok) :
    characters (ts.foldl push acc).reverse = characters acc.reverse ++ characters ts := by
  induction ts generalizing acc with
  | nil => simp [characters]
  | cons x xs ih => simp [List.foldl_cons, ih, charsPush, characters, List.append_assoc]

theorem merge_preserves_input (ts : List Tok) :
    characters (mergeTokens ts) = characters ts := by
  change characters (ts.foldl push []).reverse = characters ts
  simpa [characters] using charsFold ts []

end Chrom.TokenLaws
