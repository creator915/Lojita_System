import LojitaCtx.Posix.Types

namespace LojitaSys.Scope.ScopedPath
open LojitaCtx.Posix

/- ## 1. Validated Path Segment Algebra -/

/-- ASCII `'/'` byte (47). -/
def slashByte : UInt8 := 47

/-- ASCII `'.'` byte (46). -/
def dotByte : UInt8 := 46

/-- ASCII `'\x00'` NUL byte (0). -/
def nulByte : UInt8 := 0

/-- Algebraic validity predicate for a single path segment:
    non-empty, free of `'/'` and `'\x00'`, and distinct from `"."` and `".."`. -/
def ValidSegmentBytes (seg : Bytes) : Prop :=
  seg ≠ [] ∧
  (∀ b ∈ seg, b ≠ slashByte ∧ b ≠ nulByte) ∧
  seg ≠ [dotByte] ∧
  seg ≠ [dotByte, dotByte]

/-- Total decidable validator for a single path segment. -/
def isValidSegmentBytes (seg : Bytes) : Bool :=
  !seg.isEmpty &&
  seg.all (fun b => b != slashByte && b != nulByte) &&
  seg != [dotByte] &&
  seg != [dotByte, dotByte]

theorem isValidSegmentBytes_iff (seg : Bytes) :
    isValidSegmentBytes seg = true ↔ ValidSegmentBytes seg := by
  unfold isValidSegmentBytes ValidSegmentBytes
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨⟨hNe, hAll⟩, hDot⟩, hDotDot⟩
    exact ⟨hNe, hAll, hDot, hDotDot⟩
  · rintro ⟨hNe, hAll, hDot, hDotDot⟩
    exact ⟨⟨⟨hNe, hAll⟩, hDot⟩, hDotDot⟩

/-- A single validated relative path component (guaranteed free of `/`, `\x00`, `.`, `..`). -/
structure PathSeg where
  bytes : Bytes
  valid : isValidSegmentBytes bytes = true

theorem PathSeg.ext {a b : PathSeg} (h : a.bytes = b.bytes) : a = b := by
  cases a; cases b; cases h; rfl

@[instance] def PathSeg.instDecidableEq : DecidableEq PathSeg := fun a b =>
  if h : a.bytes = b.bytes then
    isTrue (PathSeg.ext h)
  else
    isFalse (fun hEq => h (congrArg PathSeg.bytes hEq))

@[instance] def PathSeg.instRepr : Repr PathSeg where
  reprPrec s p := reprPrec s.bytes p

/-- Parse raw bytes into a single validated `PathSeg`. -/
def PathSeg.ofBytes (bs : Bytes) : Option PathSeg :=
  if h : isValidSegmentBytes bs = true then some ⟨bs, h⟩ else none

/-- Parse a UTF-8 `String` into a single validated `PathSeg`. -/
def PathSeg.ofString (s : String) : Option PathSeg :=
  PathSeg.ofBytes s.toUTF8.data.toList

/-- Render a validated `PathSeg` to UTF-8 `String` (empty fallback unreachable for valid UTF-8). -/
def PathSeg.toString (s : PathSeg) : String :=
  (String.fromUTF8? s.bytes.toByteArray).getD ""

/-- True when a segment begins with `'.'` (hidden metadata directories like `.node`, `.lojita`, `.git`). -/
def PathSeg.isHidden (s : PathSeg) : Bool :=
  s.bytes.head? == some dotByte

theorem PathSeg.valid_spec (s : PathSeg) : ValidSegmentBytes s.bytes :=
  (isValidSegmentBytes_iff s.bytes).mp s.valid

theorem PathSeg.nonempty (s : PathSeg) : s.bytes ≠ [] :=
  s.valid_spec.1

theorem PathSeg.noSlash (s : PathSeg) : ∀ b ∈ s.bytes, b ≠ slashByte :=
  fun b hb => (s.valid_spec.2.1 b hb).1

theorem PathSeg.noNul (s : PathSeg) : ∀ b ∈ s.bytes, b ≠ nulByte :=
  fun b hb => (s.valid_spec.2.1 b hb).2

theorem PathSeg.neDot (s : PathSeg) : s.bytes ≠ [dotByte] :=
  s.valid_spec.2.2.1

theorem PathSeg.neDotDot (s : PathSeg) : s.bytes ≠ [dotByte, dotByte] :=
  s.valid_spec.2.2.2

theorem PathSeg.ofBytes_eq_some_iff (bs : Bytes) (s : PathSeg) :
    PathSeg.ofBytes bs = some s ↔ bs = s.bytes := by
  unfold PathSeg.ofBytes
  split
  · rename_i h
    constructor
    · intro hEq; cases hEq; rfl
    · intro hBs; subst hBs; rfl
  · rename_i h
    constructor
    · intro hEq; cases hEq
    · intro hBs; subst hBs; exact False.elim (h s.valid)

/- ## 2. Validated Non-Empty Relative Path Algebra (`ScopedRelPath`) -/

/-- Algebraic validated non-empty relative path: a non-empty list of validated `PathSeg`s.
    By construction, cannot be empty, cannot start with `'/'`, cannot contain `'\x00'`,
    and cannot contain `"."` or `".."` segments. -/
structure ScopedRelPath where
  head : PathSeg
  tail : List PathSeg
  deriving Repr, DecidableEq

/-- Optional scoped directory path (`none` denotes the pinned capability root itself). -/
abbrev ScopedDirPath := Option ScopedRelPath

/-- Extract the non-empty list of validated segments. -/
def ScopedRelPath.segments (p : ScopedRelPath) : List PathSeg :=
  p.head :: p.tail

/-- Extract the underlying raw byte segments. -/
def ScopedRelPath.rawSegments (p : ScopedRelPath) : List Bytes :=
  p.segments.map PathSeg.bytes

/-- Construct a single-segment relative path. -/
def ScopedRelPath.single (s : PathSeg) : ScopedRelPath :=
  ⟨s, []⟩

/-- Concatenate two validated relative paths (closure under path join). -/
def ScopedRelPath.append (p₁ p₂ : ScopedRelPath) : ScopedRelPath :=
  ⟨p₁.head, p₁.tail ++ p₂.head :: p₂.tail⟩

/-- Append a single validated segment to a validated relative path. -/
def ScopedRelPath.snoc (p : ScopedRelPath) (s : PathSeg) : ScopedRelPath :=
  ⟨p.head, p.tail ++ [s]⟩

/-- Construct a `ScopedRelPath` from a list of validated segments (fails iff empty). -/
def ScopedRelPath.ofSegList : List PathSeg → Option ScopedRelPath
  | []      => none
  | s :: ss => some ⟨s, ss⟩

/-- Split a non-empty relative path into `(parentDirSegments, leafSegment)`. -/
def ScopedRelPath.parentAndLeaf (p : ScopedRelPath) : List PathSeg × PathSeg :=
  let rec go (cur : PathSeg) : List PathSeg → List PathSeg × PathSeg
    | []      => ([], cur)
    | x :: xs =>
      let (ps, leaf) := go x xs
      (cur :: ps, leaf)
  go p.head p.tail

/-- True if any segment in the path starts with `'.'`. -/
def ScopedRelPath.hasHiddenSegment (p : ScopedRelPath) : Bool :=
  p.segments.any PathSeg.isHidden

/-- Join byte segments with `'/'`. -/
def joinSlashBytes : List Bytes → Bytes
  | []        => []
  | [x]       => x
  | x :: y :: rest => x ++ [slashByte] ++ joinSlashBytes (y :: rest)

/-- Serialize a validated relative path back to canonical `'/'`-separated bytes. -/
def ScopedRelPath.toBytes (p : ScopedRelPath) : Bytes :=
  joinSlashBytes p.rawSegments

/-- Serialize a validated relative path to a UTF-8 `String`. -/
def ScopedRelPath.toString (p : ScopedRelPath) : String :=
  (String.fromUTF8? p.toBytes.toByteArray).getD ""

/-- Total byte-splitting helper matching POSIX `'/'` delimiter boundaries. -/
def splitSlashBytes : Bytes → List Bytes
  | [] => [[]]
  | b :: bs =>
    if b == slashByte then
      [] :: splitSlashBytes bs
    else
      match splitSlashBytes bs with
      | []      => [[b]]
      | r :: rs => (b :: r) :: rs

private def parseSegsBytes : List Bytes → Option (List PathSeg)
  | [] => some []
  | raw :: rest =>
    match PathSeg.ofBytes raw, parseSegsBytes rest with
    | some s, some ss => some (s :: ss)
    | _, _            => none

/-- Total parser from raw bytes to `ScopedRelPath`.
    Rejects empty paths, leading/trailing/duplicate `'/'`, NUL bytes, `"."`, and `".."`. -/
def ScopedRelPath.ofBytes (bs : Bytes) : Option ScopedRelPath :=
  if bs.isEmpty then none
  else
    match parseSegsBytes (splitSlashBytes bs) with
    | some (h :: t) => some ⟨h, t⟩
    | _             => none

/-- Total parser from UTF-8 `String` to `ScopedRelPath`. -/
def ScopedRelPath.ofString (s : String) : Option ScopedRelPath :=
  ScopedRelPath.ofBytes s.toUTF8.data.toList

/-- Total parser for directory paths under a capability root:
    `""` or `"."` maps to `some none` (the root directory itself);
    all other valid relative paths map to `some (some p)`; escapes return `none`. -/
def ScopedDirPath.ofBytes (bs : Bytes) : Option ScopedDirPath :=
  if bs.isEmpty || bs == [dotByte] then some none
  else (ScopedRelPath.ofBytes bs).map some

/-- Total UTF-8 string parser for `ScopedDirPath`. -/
def ScopedDirPath.ofString (s : String) : Option ScopedDirPath :=
  ScopedDirPath.ofBytes s.toUTF8.data.toList

/- ## 3. Closure, Non-Escape, and Parser Round-Trip Theorems -/

theorem ScopedRelPath.segments_nonempty (p : ScopedRelPath) : p.segments ≠ [] := by
  simp [ScopedRelPath.segments]

theorem ScopedRelPath.no_escape (p : ScopedRelPath) :
    ∀ s ∈ p.segments, ValidSegmentBytes s.bytes :=
  fun s _ => s.valid_spec

theorem ScopedRelPath.no_parent_traversal (p : ScopedRelPath) :
    ∀ s ∈ p.segments, s.bytes ≠ [dotByte, dotByte] ∧ s.bytes ≠ [dotByte] :=
  fun s _ => ⟨s.neDotDot, s.neDot⟩

theorem ScopedRelPath.append_segments (p₁ p₂ : ScopedRelPath) :
    (p₁.append p₂).segments = p₁.segments ++ p₂.segments :=
  rfl

theorem ScopedRelPath.snoc_segments (p : ScopedRelPath) (s : PathSeg) :
    (p.snoc s).segments = p.segments ++ [s] :=
  rfl

theorem ScopedRelPath.append_assoc (p₁ p₂ p₃ : ScopedRelPath) :
    (p₁.append p₂).append p₃ = p₁.append (p₂.append p₃) := by
  cases p₁; cases p₂; cases p₃
  simp [ScopedRelPath.append, List.append_assoc]

theorem ScopedRelPath.parentAndLeaf_append (p : ScopedRelPath) :
    p.parentAndLeaf.1 ++ [p.parentAndLeaf.2] = p.segments := by
  unfold ScopedRelPath.parentAndLeaf ScopedRelPath.segments
  have hGo : ∀ (cur : PathSeg) (xs : List PathSeg),
      let r := ScopedRelPath.parentAndLeaf.go cur xs
      r.1 ++ [r.2] = cur :: xs := by
    intro cur xs
    induction xs generalizing cur with
    | nil => rfl
    | cons x xs ih =>
      simp only [ScopedRelPath.parentAndLeaf.go, List.cons_append]
      exact congrArg (cur :: ·) (ih x)
  exact hGo p.head p.tail

private theorem joinSlashBytes_noNul :
    ∀ (segs : List Bytes), (∀ xs ∈ segs, ∀ b ∈ xs, b ≠ nulByte) →
      ∀ b ∈ joinSlashBytes segs, b ≠ nulByte
  | [], _, _, hb => by cases hb
  | [x], h, b, hb => h x (by simp) b hb
  | x :: y :: rest, h, b, hb => by
    simp only [joinSlashBytes, List.mem_append, List.mem_singleton] at hb
    rcases hb with (hx | hSl) | hTail
    · exact h x (by simp) b hx
    · subst hSl; intro hEq; cases hEq
    · exact joinSlashBytes_noNul (y :: rest) (fun xs hxs => h xs (by simp [hxs])) b hTail

theorem ScopedRelPath.no_nul_in_toBytes (p : ScopedRelPath) :
    ∀ b ∈ p.toBytes, b ≠ nulByte := by
  apply joinSlashBytes_noNul
  intro xs hxs b hb
  simp only [ScopedRelPath.rawSegments, List.mem_map] at hxs
  rcases hxs with ⟨s, _, rfl⟩
  exact s.noNul b hb

private theorem head_append_of_ne_nil {α : Type} {xs ys : List α} (h : xs ≠ []) :
    (xs ++ ys).head? = xs.head? := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons a as => rfl

theorem ScopedRelPath.not_absolute (p : ScopedRelPath) :
    p.toBytes.head? ≠ some slashByte := by
  unfold ScopedRelPath.toBytes ScopedRelPath.rawSegments ScopedRelPath.segments
  cases hTail : p.tail with
  | nil =>
    simp only [List.map, joinSlashBytes]
    intro hEq
    cases hHead : p.head.bytes with
    | nil => exact p.head.nonempty hHead
    | cons b bs =>
      rw [hHead] at hEq
      cases hEq
      exact p.head.noSlash slashByte (by rw [hHead]; exact List.mem_cons_self ..) rfl
  | cons x xs =>
    simp only [List.map, joinSlashBytes]
    rw [head_append_of_ne_nil (by simp [p.head.nonempty])]
    intro hEq
    cases hHead : p.head.bytes with
    | nil => exact p.head.nonempty hHead
    | cons b bs =>
      rw [hHead] at hEq
      cases hEq
      exact p.head.noSlash slashByte (by rw [hHead]; exact List.mem_cons_self ..) rfl

private theorem splitSlashBytes_noSlash (xs : Bytes) (hNo : ∀ b ∈ xs, b ≠ slashByte) :
    splitSlashBytes xs = [xs] := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b ≠ slashByte := hNo b (List.mem_cons_self ..)
    have hBs : ∀ c ∈ bs, c ≠ slashByte := fun c hc => hNo c (List.mem_cons_of_mem b hc)
    have hBeq : (b == slashByte) = false := beq_false_of_ne hb
    simp [splitSlashBytes, hBeq, ih hBs]

private theorem splitSlashBytes_append_slash (xs ys : Bytes) (hNo : ∀ b ∈ xs, b ≠ slashByte) :
    splitSlashBytes (xs ++ [slashByte] ++ ys) = xs :: splitSlashBytes ys := by
  induction xs with
  | nil =>
    simp [splitSlashBytes]
  | cons b bs ih =>
    have hb : b ≠ slashByte := hNo b (List.mem_cons_self ..)
    have hBs : ∀ c ∈ bs, c ≠ slashByte := fun c hc => hNo c (List.mem_cons_of_mem b hc)
    have hBeq : (b == slashByte) = false := beq_false_of_ne hb
    simp only [List.cons_append, splitSlashBytes, hBeq, Bool.false_eq_true, ↓reduceIte]
    rw [ih hBs]

private theorem splitSlashBytes_join (s : PathSeg) (ss : List PathSeg) :
    splitSlashBytes (joinSlashBytes ((s :: ss).map PathSeg.bytes)) =
      (s :: ss).map PathSeg.bytes := by
  induction ss generalizing s with
  | nil =>
    simp only [List.map, joinSlashBytes]
    exact splitSlashBytes_noSlash s.bytes s.noSlash
  | cons s₂ rest ih =>
    simp only [List.map, joinSlashBytes]
    rw [splitSlashBytes_append_slash s.bytes _ s.noSlash]
    exact congrArg (s.bytes :: ·) (ih s₂)

private theorem parseSegsBytes_map_bytes (ss : List PathSeg) :
    parseSegsBytes (ss.map PathSeg.bytes) = some ss := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map, parseSegsBytes]
    have hSeg : PathSeg.ofBytes s.bytes = some s := (PathSeg.ofBytes_eq_some_iff s.bytes s).mpr rfl
    rw [hSeg, ih]

private theorem joinSlashBytes_ne_nil (s : PathSeg) (ss : List PathSeg) :
    joinSlashBytes ((s :: ss).map PathSeg.bytes) ≠ [] := by
  cases ss with
  | nil => exact s.nonempty
  | cons s₂ rest =>
    simp only [List.map, joinSlashBytes]
    intro h
    have h1 := List.append_eq_nil_iff.mp h
    have h2 := List.append_eq_nil_iff.mp h1.1
    exact s.nonempty h2.1

/-- Canonical round-trip law: parsing the serialized bytes of any `ScopedRelPath` recovers it identically. -/
theorem ScopedRelPath.ofBytes_toBytes (p : ScopedRelPath) :
    ScopedRelPath.ofBytes p.toBytes = some p := by
  unfold ScopedRelPath.ofBytes ScopedRelPath.toBytes ScopedRelPath.rawSegments ScopedRelPath.segments
  have hNe : (joinSlashBytes ((p.head :: p.tail).map PathSeg.bytes)).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (joinSlashBytes_ne_nil p.head p.tail)
  rw [hNe]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [splitSlashBytes_join p.head p.tail, parseSegsBytes_map_bytes (p.head :: p.tail)]

private theorem parseSegsBytes_mem_valid {xs : List Bytes} {ss : List PathSeg}
    (h : parseSegsBytes xs = some ss) : ∀ raw ∈ xs, isValidSegmentBytes raw = true := by
  induction xs generalizing ss with
  | nil => intro _ hMem; cases hMem
  | cons raw rest ih =>
    simp only [parseSegsBytes] at h
    cases h1 : PathSeg.ofBytes raw with
    | none => rw [h1] at h; cases h
    | some s =>
      cases h2 : parseSegsBytes rest with
      | none => rw [h1, h2] at h; cases h
      | some ss' =>
        rw [h1, h2] at h
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hRest
        · have hEq := (PathSeg.ofBytes_eq_some_iff r s).mp h1
          rw [hEq]; exact s.valid
        · exact ih h2 r hRest

/-- Parser non-escape theorem 1: empty byte sequences are always rejected. -/
theorem ScopedRelPath.ofBytes_empty : ScopedRelPath.ofBytes [] = none := rfl

/-- Parser non-escape theorem 2: absolute paths (leading `'/'`) are always rejected. -/
theorem ScopedRelPath.ofBytes_rejects_abs (rest : Bytes) :
    ScopedRelPath.ofBytes (slashByte :: rest) = none := by
  unfold ScopedRelPath.ofBytes
  simp [splitSlashBytes, parseSegsBytes, PathSeg.ofBytes, isValidSegmentBytes]

/-- Parser non-escape theorem 3: any path containing `".."` or `"."` segment is always rejected. -/
theorem ScopedRelPath.ofBytes_rejects_dotdot (bs : Bytes)
    (hMem : [dotByte, dotByte] ∈ splitSlashBytes bs) :
    ScopedRelPath.ofBytes bs = none := by
  unfold ScopedRelPath.ofBytes
  split
  · rfl
  · cases hP : parseSegsBytes (splitSlashBytes bs) with
    | none => rfl
    | some ss =>
      have hVal := parseSegsBytes_mem_valid hP [dotByte, dotByte] hMem
      have hSpec := (isValidSegmentBytes_iff [dotByte, dotByte]).mp hVal
      exact False.elim (hSpec.2.2.2 rfl)

theorem ScopedRelPath.ofBytes_rejects_dot (bs : Bytes)
    (hMem : [dotByte] ∈ splitSlashBytes bs) :
    ScopedRelPath.ofBytes bs = none := by
  unfold ScopedRelPath.ofBytes
  split
  · rfl
  · cases hP : parseSegsBytes (splitSlashBytes bs) with
    | none => rfl
    | some ss =>
      have hVal := parseSegsBytes_mem_valid hP [dotByte] hMem
      have hSpec := (isValidSegmentBytes_iff [dotByte]).mp hVal
      exact False.elim (hSpec.2.2.1 rfl)

end LojitaSys.Scope.ScopedPath
