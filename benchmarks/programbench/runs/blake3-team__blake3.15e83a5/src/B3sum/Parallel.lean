import LojitaCtx.Posix.Types
namespace B3sum.Parallel

def mapGroups {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs =>
    let jobs := xs.map (fun a => Task.spawn (fun _ => f a))
    f x :: jobs.map Task.get

theorem mapGroups_eq_map {α β : Type} (f : α → β) (xs : List α) :
    mapGroups f xs = xs.map f := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    simp [mapGroups, List.map_map, Function.comp_def]
    intro a _
    rfl

end B3sum.Parallel
