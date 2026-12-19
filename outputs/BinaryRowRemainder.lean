import AffineRowConsistency
import Mathlib.Data.List.Find

/-! A verified row-echelon reducer and its reusable linear remainder map. -/
namespace BinaryRowRemainder

open AffinePivotDefect (F₂ bit_cases)
open Submodule

variable {I : Type} [DecidableEq I]

abbrev Row (I : Type) := I → F₂
abbrev Pivot (I : Type) := I × Row I

def cancel (i : I) (p : Row I) : Row I →ₗ[F₂] Row I :=
  LinearMap.id + (LinearMap.proj i).smulRight p

omit [DecidableEq I] in
theorem cancel_apply (i : I) (p q : Row I) : cancel i p q = q + q i • p := rfl

private theorem xor_self (a : F₂) : a + a = 0 := by
  rcases bit_cases a with eq | eq
  · simp [eq]
  · rw [eq]
    decide

omit [DecidableEq I] in
theorem cancel_zero_at (i : I) (p q : Row I) (pivot : p i = 1) :
    cancel i p q i = 0 := by
  change q i + q i * p i = 0
  rw [pivot, mul_one, xor_self]

def echelon : List I → List (Row I) → List (Pivot I)
  | [], _ => []
  | i :: rest, rows =>
    match rows.find? (fun p => decide (p i = 1)) with
    | none => echelon rest rows
    | some p => (i, p) :: echelon rest (rows.map (cancel i p))

def spanRows (rows : List (Row I)) : Submodule F₂ (Row I) :=
  Submodule.span F₂ {r | r ∈ rows}

omit [DecidableEq I] in
theorem inSpan_of_member (rows : List (Row I)) {r : Row I} (h : r ∈ rows) :
    r ∈ spanRows rows := Submodule.subset_span h

omit [DecidableEq I] in
private theorem span_cons (p : Row I) (rows : List (Row I)) :
    spanRows (p :: rows) = Submodule.span F₂ {p} ⊔ spanRows rows := by
  unfold spanRows
  rw [← Submodule.span_union]
  congr 1
  ext r
  simp

omit [DecidableEq I] in
private theorem cancel_span (i : I) (p : Row I) (rows : List (Row I)) (found : p ∈ rows) :
    spanRows (p :: rows.map (cancel i p)) = spanRows rows := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro r hr
    rcases List.mem_cons.mp hr with rfl | rest
    · exact inSpan_of_member rows found
    · obtain ⟨q, inRows, rfl⟩ := List.mem_map.mp rest
      exact add_mem (inSpan_of_member rows inRows) (smul_mem _ _ (inSpan_of_member rows found))
  · apply Submodule.span_le.mpr
    intro q hq
    have source : q ∈ rows := hq
    have pivot : p ∈ spanRows (p :: rows.map (cancel i p)) := inSpan_of_member _ (by simp)
    have image : cancel i p q ∈ spanRows (p :: rows.map (cancel i p)) :=
      inSpan_of_member _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, source, rfl⟩))
    have original : cancel i p q + q i • p = q := by
      rw [cancel_apply, add_assoc, ← add_smul, xor_self, zero_smul, add_zero]
    rw [← original]
    exact add_mem image (smul_mem _ _ pivot)

theorem echelon_span (cols : List I) (rows : List (Row I))
    (covered : ∀ r ∈ rows, ∀ j ∉ cols, r j = 0) :
    spanRows ((echelon cols rows).map Prod.snd) = spanRows rows := by
  induction cols generalizing rows with
  | nil =>
    change spanRows [] = _
    have zero : spanRows rows ≤ ⊥ := Submodule.span_le.mpr (by
      intro r hr
      have eq : r = 0 := by
        funext j
        exact covered r hr j (by simp)
      simp [eq])
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro r hr
      exact False.elim (List.not_mem_nil hr)
    · have emptyLe : (⊥ : Submodule F₂ (Row I)) ≤ spanRows [] := bot_le
      exact zero.trans emptyLe
  | cons i tail ih =>
    cases found : rows.find? (fun p => decide (p i = 1)) with
    | none =>
      have atI : ∀ r ∈ rows, r i = 0 := by
        intro r hr
        rcases bit_cases (r i) with zero | one
        · exact zero
        · exact ((List.find?_eq_none.mp found) r hr (by simp [one])).elim
      have smaller : ∀ r ∈ rows, ∀ j ∉ tail, r j = 0 := by
        intro r hr j absent
        by_cases same : j = i
        · subst j
          exact atI r hr
        · exact covered r hr j (by simp [same, absent])
      simpa [echelon, found] using ih rows smaller
    | some p =>
      have src : p ∈ rows := List.mem_of_find?_eq_some found
      have value : p i = 1 := of_decide_eq_true
        (List.find?_some (p := fun q : Row I => decide (q i = 1)) found)
      have smaller : ∀ r ∈ rows.map (cancel i p), ∀ j ∉ tail, r j = 0 := by
        intro r hr j absent
        obtain ⟨old, fromRows, rfl⟩ := List.mem_map.mp hr
        by_cases same : j = i
        · subst j
          exact cancel_zero_at _ _ _ value
        · have outside : j ∉ i :: tail := by simp [same, absent]
          change old j + old i * p j = 0
          simp [covered old fromRows j outside, covered p src j outside]
      simp only [echelon, found, List.map_cons]
      rw [span_cons, ih _ smaller, ← span_cons, cancel_span _ _ _ src]

omit [DecidableEq I] in
theorem span_zero_at (rows : List (Row I)) (i : I) (zero : ∀ r ∈ rows, r i = 0)
    {r : Row I} (inside : r ∈ spanRows rows) : r i = 0 := by
  have kill : spanRows rows ≤ LinearMap.ker (LinearMap.proj i : Row I →ₗ[F₂] F₂) :=
    Submodule.span_le.mpr fun q h => LinearMap.mem_ker.mpr (zero q h)
  exact LinearMap.mem_ker.mp (kill inside)

def Good (basis : List (Pivot I)) : Prop :=
  (∀ p ∈ basis, p.2 p.1 = 1) ∧
    basis.Pairwise (fun first next => next.2 first.1 = 0)

theorem echelon_good (cols : List I) (rows : List (Row I))
    (covered : ∀ r ∈ rows, ∀ j ∉ cols, r j = 0) : Good (echelon cols rows) := by
  induction cols generalizing rows with
  | nil => simp [Good, echelon]
  | cons i tail ih =>
    cases found : rows.find? (fun p => decide (p i = 1)) with
    | none =>
      have atI : ∀ r ∈ rows, r i = 0 := by
        intro r hr
        rcases bit_cases (r i) with zero | one
        · exact zero
        · exact ((List.find?_eq_none.mp found) r hr (by simp [one])).elim
      have smaller : ∀ r ∈ rows, ∀ j ∉ tail, r j = 0 := by
        intro r hr j absent
        by_cases same : j = i
        · subst j
          exact atI r hr
        · exact covered r hr j (by simp [same, absent])
      simpa [echelon, found] using ih rows smaller
    | some p =>
      have src : p ∈ rows := List.mem_of_find?_eq_some found
      have value : p i = 1 := of_decide_eq_true
        (List.find?_some (p := fun q : Row I => decide (q i = 1)) found)
      let changed := rows.map (cancel i p)
      have zero : ∀ r ∈ changed, r i = 0 := by
        intro r hr
        obtain ⟨old, _, rfl⟩ := List.mem_map.mp hr
        exact cancel_zero_at _ _ _ value
      have smaller : ∀ r ∈ changed, ∀ j ∉ tail, r j = 0 := by
        intro r hr j absent
        by_cases same : j = i
        · subst j
          exact zero r hr
        · obtain ⟨old, fromRows, rfl⟩ := List.mem_map.mp hr
          have outside : j ∉ i :: tail := by simp [same, absent]
          change old j + old i * p j = 0
          simp [covered old fromRows j outside, covered p src j outside]
      have valid := ih changed smaller
      simp only [echelon, found]
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_, valid.2⟩⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | fromTail
        · exact value
        · exact valid.1 q fromTail
      · intro q fromTail
        have member : q.2 ∈ spanRows ((echelon tail changed).map Prod.snd) :=
          inSpan_of_member _ (List.mem_map.mpr ⟨q, fromTail, rfl⟩)
        rw [echelon_span tail changed smaller] at member
        exact span_zero_at changed i zero member

def remainder : List (Pivot I) → Row I →ₗ[F₂] Row I
  | [] => LinearMap.id
  | p :: tail => (remainder tail).comp (cancel p.1 p.2)

omit [DecidableEq I] in
private theorem remainder_kills (basis : List (Pivot I)) (good : Good basis)
    (p : Pivot I) (member : p ∈ basis) : remainder basis p.2 = 0 := by
  induction basis with
  | nil => simp at member
  | cons head tail ih =>
    have smaller : Good tail :=
      ⟨fun p h => good.1 p (List.mem_cons_of_mem _ h), (List.pairwise_cons.mp good.2).2⟩
    rcases List.mem_cons.mp member with rfl | fromTail
    · have image : cancel p.1 p.2 p.2 = 0 := by
        rw [cancel_apply, good.1 p (by simp), one_smul]
        funext i
        exact xor_self (p.2 i)
      simp [remainder, image]
    · have zero := (List.pairwise_cons.mp good.2).1 p fromTail
      have image : cancel head.1 head.2 p.2 = p.2 := by rw [cancel_apply, zero, zero_smul, add_zero]
      simpa [remainder, image] using ih smaller fromTail

omit [DecidableEq I] in
private theorem remainder_difference (basis : List (Pivot I)) (q : Row I) :
    q + remainder basis q ∈ spanRows (basis.map Prod.snd) := by
  induction basis generalizing q with
  | nil =>
    have eq : q + q = 0 := by funext i; exact xor_self (q i)
    simp [remainder, eq]
  | cons p tail ih =>
    let changed := cancel p.1 p.2 q
    have atTail : changed + remainder tail changed ∈ spanRows ((p :: tail).map Prod.snd) := by
      apply (Submodule.span_mono ?_) (ih changed)
      intro v hv
      exact List.mem_cons_of_mem _ hv
    have removed : q p.1 • p.2 ∈ spanRows ((p :: tail).map Prod.snd) :=
      smul_mem _ _ (inSpan_of_member _ (by simp))
    have sum : q p.1 • p.2 + changed + remainder tail changed = q + remainder (p :: tail) q := by
      let v := q p.1 • p.2
      have vv : v + v = 0 := by funext i; exact xor_self (v i)
      change (v + (q + v)) + remainder tail changed = q + remainder tail changed
      calc
        (v + (q + v)) + remainder tail changed = (q + (v + v)) + remainder tail changed := by ac_rfl
        _ = _ := by rw [vv, add_zero]
    rw [← sum, add_assoc]
    exact add_mem removed atTail

omit [DecidableEq I] in
theorem remainder_zero_iff (basis : List (Pivot I)) (good : Good basis) (q : Row I) :
    remainder basis q = 0 ↔ q ∈ spanRows (basis.map Prod.snd) := by
  constructor
  · intro zero
    simpa [zero] using remainder_difference basis q
  · intro inside
    apply LinearMap.mem_ker.mp
    apply (Submodule.span_le.mpr ?_) inside
    intro r member
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp member
    exact LinearMap.mem_ker.mpr (remainder_kills basis good p hp)

omit [DecidableEq I] in
theorem echelon_length (cols : List I) (rows : List (Row I)) :
    (echelon cols rows).length ≤ cols.length := by
  induction cols generalizing rows with
  | nil => simp [echelon]
  | cons i tail ih =>
    cases found : rows.find? (fun p => decide (p i = 1))
    · simpa [echelon, found] using (ih rows).trans (Nat.le_succ _)
    · simpa [echelon, found] using Nat.succ_le_succ (ih _)

end BinaryRowRemainder

#print axioms BinaryRowRemainder.echelon_span
#print axioms BinaryRowRemainder.echelon_good
#print axioms BinaryRowRemainder.remainder_zero_iff
#print axioms BinaryRowRemainder.echelon_length
