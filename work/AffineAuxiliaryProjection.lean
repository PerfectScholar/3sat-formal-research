import AffineGateRows

/-! Eliminate an auxiliary coordinate and replay its recorded pivot to lift witnesses. -/
namespace AffineAuxiliaryProjection

open AffinePivotDefect (F₂ bit_cases)
open BooleanWitnessCircuitCNF (asBit)
open AffineGateRows BinaryRowRemainder
open LocalWitnessRepair (overwrite)
open SignedPropagationSubstitution (signedValue)
open Finset
open scoped BigOperators

def Holds {n : Nat} (rows : List (Equation n)) (a : Fin n → Bool) : Prop :=
  ∀ r ∈ rows, evaluate a r = 0

private theorem bit_twice (p : F₂) : p + p = 0 := by
  rcases bit_cases p with h | h <;> rw [h] <;> decide

theorem eval_overwrite {n : Nat} (a : Fin n → Bool) (x : Fin n) (b : Bool) (r : Equation n) :
    evaluate (overwrite a x b) r =
      evaluate a r + (asBit (a x) + asBit b) * r (some x) := by
  let j : Coord n := some x
  change (∑ k, r k * encoded (overwrite a x b) k) =
    (∑ k, r k * encoded a k) + (asBit (a x) + asBit b) * r j
  have elsewhere : (∑ k ∈ univ.erase j, r k * encoded (overwrite a x b) k) =
      ∑ k ∈ univ.erase j, r k * encoded a k := by
    apply sum_congr rfl
    intro k inRest
    have other := (mem_erase.mp inRest).1
    cases k with
    | none => rfl
    | some v =>
      have unequal : v ≠ x := fun h => other (congrArg some h)
      simp [encoded, overwrite, unequal]
  rw [← sum_erase_add univ (fun k => r k * encoded (overwrite a x b) k) (mem_univ j),
    ← sum_erase_add univ (fun k => r k * encoded a k) (mem_univ j), elsewhere]
  have jVal : encoded (overwrite a x b) j = asBit b := by simp [j, encoded, overwrite]
  have jOrig : encoded a j = asBit (a x) := rfl
  rw [jVal, jOrig, add_mul]
  symm
  calc
    _ = (∑ k ∈ univ.erase j, r k * encoded a k) +
        ((asBit (a x) * r j + asBit (a x) * r j) + r j * asBit b) := by ac_rfl
    _ = _ := by rw [bit_twice, zero_add]

structure Record (n : Nat) where
  x : Fin n
  pivot : Option (Equation n)

def select {n : Nat} (x : Fin n) (rows : List (Equation n)) : Option (Equation n) :=
  rows.find? (fun p => decide (p (some x) = 1))

def after {n : Nat} (x : Fin n) (choice : Option (Equation n)) (rows : List (Equation n)) :
    List (Equation n) :=
  match choice with
  | none => rows
  | some p => rows.map fun q => materialize (cancel (some x) p q)

theorem after_length {n : Nat} (x : Fin n) (picked : Option (Equation n)) (rows : List (Equation n)) :
    (after x picked rows).length = rows.length := by
  cases picked <;> simp [after]

def restoreStep {n : Nat} (step : Record n) (a : Fin n → Bool) : Fin n → Bool :=
  match step.pivot with
  | none => a
  | some p => overwrite a step.x (signedValue (a step.x) (decide (evaluate a p = 1)))

private theorem selected_one {n : Nat} (x : Fin n) (rows : List (Equation n)) (p : Equation n)
    (picked : select x rows = some p) : p (some x) = 1 :=
  of_decide_eq_true (List.find?_some (p := fun q : Equation n => decide (q (some x) = 1)) picked)

private theorem not_selected_zero {n : Nat} (x : Fin n) (rows : List (Equation n))
    (picked : select x rows = none) : ∀ r ∈ rows, r (some x) = 0 := by
  intro r member
  rcases bit_cases (r (some x)) with eq | eq
  · exact eq
  · exact ((List.find?_eq_none.mp (show rows.find? (fun p => decide (p (some x) = 1)) = none from picked))
      r member (by simp [eq])).elim

theorem one_zero {n : Nat} (x : Fin n) (rows : List (Equation n)) :
    ∀ q ∈ after x (select x rows) rows, q (some x) = 0 := by
  cases pick : select x rows with
  | none => simpa [after, pick] using not_selected_zero x rows pick
  | some p =>
    intro q h
    rw [after] at h
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    rw [materialize_eq]
    exact cancel_zero_at _ _ _ (selected_one x rows p pick)

theorem prior_zero {n : Nat} (x y : Fin n) (rows : List (Equation n))
    (prior : ∀ q ∈ rows, q (some y) = 0) :
    ∀ q ∈ after x (select x rows) rows, q (some y) = 0 := by
  cases pick : select x rows with
  | none => simpa [after, pick] using prior
  | some p =>
    have pIn : p ∈ rows := List.mem_of_find?_eq_some
      (show rows.find? (fun q => decide (q (some x) = 1)) = some p from pick)
    intro q member
    rw [after] at member
    obtain ⟨r, present, rfl⟩ := List.mem_map.mp member
    rw [materialize_eq, cancel_apply]
    change r (some y) + r (some x) * p (some y) = 0
    simp [prior r present, prior p pIn]

theorem one_projects {n : Nat} (x : Fin n) (rows : List (Equation n)) (a : Fin n → Bool)
    (model : Holds rows a) : Holds (after x (select x rows) rows) a := by
  cases pick : select x rows with
  | none => simpa [after, pick] using model
  | some p =>
    have pIn : p ∈ rows := List.mem_of_find?_eq_some
      (show rows.find? (fun q => decide (q (some x) = 1)) = some p from pick)
    intro q present
    rw [after] at present
    obtain ⟨r, member, rfl⟩ := List.mem_map.mp present
    simp [materialize_eq, cancel_apply, model r member, model p pIn]

private theorem toggles (b : Bool) (d : F₂) :
    asBit b + asBit (signedValue b (decide (d = 1))) = d := by
  rcases bit_cases d with h | h <;> rw [h] <;> cases b <;> decide

theorem one_lifts {n : Nat} (x : Fin n) (rows : List (Equation n)) (a : Fin n → Bool)
    (model : Holds (after x (select x rows) rows) a) :
    Holds rows (restoreStep ⟨x, select x rows⟩ a) := by
  cases pick : select x rows with
  | none =>
    simpa [after, restoreStep, pick] using model
  | some p =>
    let b := signedValue (a x) (decide (evaluate a p = 1))
    let new := overwrite a x b
    have one := selected_one x rows p pick
    have pZero : evaluate new p = 0 := by
      rw [show evaluate new p = evaluate a p + (asBit (a x) + asBit b) * p (some x)
        from eval_overwrite _ _ _ _]
      rw [show asBit (a x) + asBit b = evaluate a p from toggles _ _, one, mul_one, bit_twice]
    simp only [restoreStep]
    intro r member
    let reduced := materialize (cancel (some x) p r)
    have included : reduced ∈ after x (select x rows) rows := by
      rw [pick, after]
      exact List.mem_map.mpr ⟨r, member, rfl⟩
    have value := model reduced included
    have gone := one_zero x rows reduced included
    have extended : evaluate new reduced = 0 := by
      rw [show evaluate new reduced = evaluate a reduced + (asBit (a x) + asBit b) * reduced (some x)
        from eval_overwrite _ _ _ _]
      simp [value, gone]
    change evaluate new r = 0
    simpa [reduced, cancel_apply, pZero] using extended

def reduce {n : Nat} : List (Fin n) → List (Equation n) → List (Equation n) × List (Record n)
  | [], rows => (rows, [])
  | x :: tail, rows =>
    let picked := select x rows
    let result := reduce tail (after x picked rows)
    (result.1, ⟨x, picked⟩ :: result.2)

def lift {n : Nat} : List (Record n) → (Fin n → Bool) → Fin n → Bool
  | [], a => a
  | step :: tail, a => restoreStep step (lift tail a)

theorem reduce_length {n : Nat} (hidden : List (Fin n)) (rows : List (Equation n)) :
    (reduce hidden rows).1.length = rows.length := by
  induction hidden generalizing rows with
  | nil => rfl
  | cons x tail ih =>
    simp only [reduce]
    rw [ih, after_length]

theorem trail_length {n : Nat} (hidden : List (Fin n)) (rows : List (Equation n)) :
    (reduce hidden rows).2.length = hidden.length := by
  induction hidden generalizing rows with
  | nil => rfl
  | cons x tail ih => simp [reduce, ih]

theorem projected {n : Nat} (hidden : List (Fin n)) (rows : List (Equation n)) (a : Fin n → Bool)
    (model : Holds rows a) : Holds (reduce hidden rows).1 a := by
  induction hidden generalizing rows with
  | nil => exact model
  | cons x tail ih => exact ih _ (one_projects x rows a model)

theorem lifted {n : Nat} (hidden : List (Fin n)) (rows : List (Equation n)) (a : Fin n → Bool)
    (model : Holds (reduce hidden rows).1 a) : Holds rows (lift (reduce hidden rows).2 a) := by
  induction hidden generalizing rows with
  | nil => exact model
  | cons x tail ih => exact one_lifts x rows _ (ih _ model)

theorem lift_visible {n : Nat} (hidden : List (Fin n)) (rows : List (Equation n)) (a : Fin n → Bool)
    (x : Fin n) (visible : x ∉ hidden) : lift (reduce hidden rows).2 a x = a x := by
  induction hidden generalizing rows with
  | nil => rfl
  | cons y tail ih =>
    have apart : x ≠ y := fun h => visible (List.mem_cons.mpr (Or.inl h))
    have absent : x ∉ tail := fun h => visible (List.mem_cons_of_mem _ h)
    cases h : select y rows <;> simp [reduce, lift, restoreStep, h, overwrite, apart, ih _ absent]

private theorem reduce_keeps_zero {n : Nat} (hidden : List (Fin n)) (rows : List (Equation n))
    (x : Fin n) (prior : ∀ q ∈ rows, q (some x) = 0) :
    ∀ q ∈ (reduce hidden rows).1, q (some x) = 0 := by
  induction hidden generalizing rows with
  | nil => exact prior
  | cons y tail ih => exact ih _ (prior_zero y x rows prior)

theorem hidden_zero {n : Nat} (hidden : List (Fin n)) (rows : List (Equation n)) (x : Fin n)
    (isHidden : x ∈ hidden) : ∀ q ∈ (reduce hidden rows).1, q (some x) = 0 := by
  induction hidden generalizing rows with
  | nil => simp at isHidden
  | cons y tail ih =>
    rcases List.mem_cons.mp isHidden with rfl | inTail
    · exact reduce_keeps_zero tail _ _ (one_zero x rows)
    · exact ih _ inTail

theorem cost_bound {n : Nat} (hidden : List (Fin n)) (rows : List (Equation n)) :
    rowWrites (hidden.map some) rows ≤ hidden.length * rows.length := by
  simpa only [List.length_map] using rowWrites_bound (hidden.map some) rows

def visibleVars {n : Nat} (hidden : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun x => decide (x ∉ hidden))

theorem visibleVars_mem {n : Nat} (hidden : List (Fin n)) (x : Fin n) :
    x ∈ visibleVars hidden ↔ x ∉ hidden := by
  simp [visibleVars]

def visibleCols {n : Nat} (hidden : List (Fin n)) : List (Coord n) :=
  none :: (visibleVars hidden).map some

def compactRows {n : Nat} (hidden : List (Fin n)) (rows : List (Equation n)) : List (Equation n) :=
  (denseBasis (visibleCols hidden) rows).map Prod.snd

def compact {n : Nat} (hidden : List (Fin n)) (rows : List (Equation n)) : List (Equation n) :=
  compactRows hidden (reduce hidden rows).1

theorem compact_size {n : Nat} (hidden : List (Fin n)) (rows : List (Equation n)) :
    (compact hidden rows).length ≤ 1 + (visibleVars hidden).length := by
  simpa [compact, compactRows, denseBasis_eq, visibleCols, Nat.add_comm] using
    echelon_length (visibleCols hidden) (reduce hidden rows).1

theorem compact_span {n : Nat} (hidden : List (Fin n)) (rows : List (Equation n)) :
    spanRows (compact hidden rows) = spanRows (reduce hidden rows).1 := by
  unfold compact compactRows
  rw [denseBasis_eq]
  apply echelon_span
  intro q member j absent
  cases j with
  | none => exact (absent (by simp [visibleCols])).elim
  | some x =>
    have inside : x ∈ hidden := by
      by_contra outside
      apply absent
      exact List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨x, (visibleVars_mem hidden x).mpr outside, rfl⟩)
    exact hidden_zero hidden rows x inside q member

private theorem holds_span {n : Nat} (rows : List (Equation n)) (a : Fin n → Bool) :
    Holds rows a ↔ spanRows rows ≤ LinearMap.ker (evaluate a) := by
  constructor
  · intro known
    exact Submodule.span_le.mpr (fun r h => LinearMap.mem_ker.mpr (known r h))
  · intro known r h
    exact LinearMap.mem_ker.mp (known (inSpan_of_member _ h))

theorem compact_holds {n : Nat} (hidden : List (Fin n)) (rows : List (Equation n)) (a : Fin n → Bool) :
    Holds (compact hidden rows) a ↔ Holds (reduce hidden rows).1 a := by
  rw [holds_span, compact_span, ← holds_span]

theorem compact_hidden_zero {n : Nat} (hidden : List (Fin n)) (rows : List (Equation n)) (x : Fin n)
    (isHidden : x ∈ hidden) (q : Equation n) (member : q ∈ compact hidden rows) :
    q (some x) = 0 := by
  have spans := inSpan_of_member (compact hidden rows) member
  rw [compact_span] at spans
  exact span_zero_at _ _ (hidden_zero hidden rows x isHidden) spans

theorem projection_writes_bound {n : Nat} (hidden : List (Fin n)) (rows : List (Equation n)) :
    rowWrites (hidden.map some) rows +
      rowWrites (visibleCols hidden) (reduce hidden rows).1 ≤
      (hidden.length + (1 + (visibleVars hidden).length)) * rows.length := by
  have one := cost_bound hidden rows
  have two := rowWrites_bound (visibleCols hidden) (reduce hidden rows).1
  rw [reduce_length] at two
  simpa [visibleCols, Nat.add_mul, Nat.add_comm] using Nat.add_le_add one two

end AffineAuxiliaryProjection

#print axioms AffineAuxiliaryProjection.lifted
#print axioms AffineAuxiliaryProjection.lift_visible
#print axioms AffineAuxiliaryProjection.hidden_zero
#print axioms AffineAuxiliaryProjection.cost_bound
#print axioms AffineAuxiliaryProjection.compact_size
#print axioms AffineAuxiliaryProjection.compact_holds
#print axioms AffineAuxiliaryProjection.projection_writes_bound
#print axioms AffineAuxiliaryProjection.trail_length
#print axioms AffineAuxiliaryProjection.compact_hidden_zero
