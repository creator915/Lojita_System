import LojitaSys.Ui.Base

namespace LojitaSys.Ui.Proofs
open LojitaSys.Ui.Base

theorem covers_iff (r : Rect) (p : Point) :
    r.covers p = true ↔
      r.origin.x ≤ p.x ∧ p.x < r.origin.x + r.width ∧
      r.origin.y ≤ p.y ∧ p.y < r.origin.y + r.height := by
  simp [Rect.covers]

theorem separated_no_shared_pixel {a b : Rect} {p : Point}
    (hab : a.separated b) (ha : a.covers p = true) (hb : b.covers p = true) : False := by
  have := (covers_iff a p).mp ha
  have := (covers_iff b p).mp hb
  unfold Rect.separated at hab
  omega

theorem zero_width_empty {r : Rect} (hw : r.width = 0) (p : Point) :
    r.covers p = false := by
  simp [Rect.covers, hw]
  omega

/-- For a stack with arbitrary overlaps, the ink at a pixel comes from exactly the hit node,
    or the pixel is transparent and there is no hit. -/
theorem paint_eq_hit (s : Scene) (p : Point) :
    paintAt s p = (hitTest s p).map UiNode.ink := by
  induction s with
  | nil => rfl
  | cons n rest ih =>
    cases h : n.bounds.covers p <;> simp_all [hitTest, paintAt, List.find?_cons]

theorem hit_covers {s : Scene} {p : Point} {n : UiNode} (hit : hitTest s p = some n) :
    n.bounds.covers p = true := List.find?_some (p := fun u : UiNode => u.bounds.covers p) hit

/-- The external string itself (not just a classifier tag) has this grammar. Both HTTP
    alternatives end the authority with decimal port digits followed by an empty or slash route. -/
def LocalSpelling (s : String) : Prop :=
  (∃ (n : Nat) (r : String), (0 < n ∧ n < 65536) ∧ safeRoute r = true ∧
    (r.isEmpty = true ∨ r.startsWith "/" = true) ∧
    (s = "http://127.0.0.1:" ++ toString n ++ r ∨
     s = "http://localhost:" ++ toString n ++ r)) ∨
  (∃ d : String, safePayload d = true ∧ s = "data:text/html," ++ d) ∨
  (s.startsWith "/" = false ∧ s.contains ':' = false ∧ safeHtmlRel s = true)

private theorem authority_ends {r : String} (h : safeRoute r = true) :
    r.isEmpty = true ∨ r.startsWith "/" = true := by
  cases he : r.isEmpty <;> cases hs : r.startsWith "/" <;> simp_all [safeRoute]

private theorem relative_unschemed {s : String} (h : safeHtmlRel s = true) :
    s.startsWith "/" = false ∧ s.contains ':' = false := by
  cases hs : s.startsWith "/" <;> cases hc : s.contains ':' <;> simp_all [safeHtmlRel, safeRel]

theorem local_spelling (t : UiTargetUrl) : LocalSpelling t.spelling := by
  cases t with
  | http host port route =>
    refine Or.inl ⟨port.val, route.val, port.property, route.property, authority_ends route.property, ?_⟩
    cases host
    · exact Or.inl rfl
    · exact Or.inr rfl
  | dataHtml d => exact Or.inr (Or.inl ⟨d.val, d.property, rfl⟩)
  | scratchHtml s =>
    have hr := relative_unschemed s.property
    exact Or.inr (Or.inr ⟨hr.1, hr.2, s.property⟩)

private theorem checked {s : String} {t : UiTargetUrl} (o : Option UiTargetUrl)
    (h : o.filter (fun u => u.spelling == s) = some t) : t.spelling = s := by
  cases o with
  | none => cases h
  | some u =>
    by_cases heq : u.spelling = s
    · simp [Option.filter, heq] at h
      exact h ▸ heq
    · simp [Option.filter, heq] at h

theorem accepted_is_local {s : String} {t : UiTargetUrl} (h : UiTargetUrl.parse s = some t) :
    LocalSpelling s := checked _ h ▸ local_spelling t

/-- Positive controls and rejection cases for the authority/path boundary and encoded data. -/
def urlRegression : Bool :=
  ["http://127.0.0.1:1", "http://localhost:65535/a-b/c", "cards/demo.html",
   "data:text/html,%3Ch1%3EHi%3C/h1%3E"].all (fun s => (UiTargetUrl.parse s).isSome) &&
  ["http://127.0.0.1:80@elsewhere/", "http://localhost:80.evil/", "https://localhost:80/",
   "http://example.test:80/app.html", "https://example.test/app.html", "http://localhost:0/", "http://localhost:65536/", "http://localhost:80/%2e%2e/",
   "http://localhost:80//x", "http://localhost:80/../x", "file:///tmp/index.html",
   "../index.html", ".node/a.html", "x;touch.html", "data:text/html,$(x)",
   "data:text/html,%3"].all (fun s => (UiTargetUrl.parse s).isNone)

end LojitaSys.Ui.Proofs
