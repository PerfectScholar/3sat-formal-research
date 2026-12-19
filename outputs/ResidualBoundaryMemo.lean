import ResidualBatchSeparatorSchedule
import ResidualRegionalPhases

/-! Identical connected residual keys share an answer across boundary phases. -/
namespace CanonicalResidual.BatchSeparators

open scoped BigOperators

def phaseChildren (f : Key) (boundary bits : Finset Nat) : Finset Key :=
  let child := residual f boundary bits
  (Components.blocks child).image (Components.part child)

def childPlans (f : Key) (boundary : Finset Nat) : Finset (Finset Key) :=
  (legalBoundaryPhases f boundary).image (phaseChildren f boundary)

def childMenu (f : Key) (boundary : Finset Nat) : Finset Key :=
  (childPlans f boundary).biUnion id

def evaluatePlans (plans : Finset (Finset Key)) (solve : Key → Bool) : Bool :=
  let table := (plans.biUnion id).image fun key => (key,solve key)
  decide (∃ branch ∈ plans, ∀ key ∈ branch, (key,true) ∈ table)

theorem evaluatePlans_spec (plans : Finset (Finset Key)) (solve : Key → Bool) :
    evaluatePlans plans solve = true ↔ ∃ branch ∈ plans, ∀ key ∈ branch, solve key = true := by
  let table := (plans.biUnion id).image fun key => (key,solve key)
  have lookup {branch : Finset Key} (listed : branch ∈ plans) {key : Key} (used : key ∈ branch) :
      (key,true) ∈ table ↔ solve key = true := by
    constructor
    · intro stored
      obtain ⟨other,_,equal⟩ := Finset.mem_image.mp stored
      obtain ⟨rfl,result⟩ := Prod.mk.inj equal
      exact result
    · intro result
      exact Finset.mem_image.mpr ⟨key,Finset.mem_biUnion.mpr ⟨branch,listed,used⟩,Prod.ext rfl result⟩
  simp only [evaluatePlans,decide_eq_true_eq]
  constructor
  · rintro ⟨branch,listed,answers⟩
    exact ⟨branch,listed,fun key used => (lookup listed used).mp (answers key used)⟩
  · rintro ⟨branch,listed,answers⟩
    exact ⟨branch,listed,fun key used => (lookup listed used).mpr (answers key used)⟩

theorem sat_iff_childPlans (f : Key) (boundary : Finset Nat) :
    Sat f ↔ ∃ branch ∈ childPlans f boundary, ∀ key ∈ branch, Sat key := by
  rw [sat_iff_assignments f boundary]
  constructor
  · rintro ⟨bits,allowed,model⟩
    obtain ⟨noEmpty,parts⟩ := (Components.sat_iff _).mp model
    have legal := mem_legalBoundaryPhases.mpr ⟨allowed,noEmpty⟩
    refine ⟨phaseChildren f boundary bits,Finset.mem_image.mpr ⟨bits,legal,rfl⟩,?_⟩
    intro key used
    obtain ⟨side,listed,rfl⟩ := Finset.mem_image.mp used
    exact parts side listed
  · rintro ⟨branch,listed,parts⟩
    obtain ⟨bits,legal,rfl⟩ := Finset.mem_image.mp listed
    obtain ⟨allowed,noEmpty⟩ := mem_legalBoundaryPhases.mp legal
    refine ⟨bits,allowed,(Components.sat_iff _).mpr ⟨noEmpty,fun side used => ?_⟩⟩
    exact parts _ (Finset.mem_image.mpr ⟨side,used,rfl⟩)

def memoSolvePiece (k cap : Nat) : Nat → Key → Bool
  | 0, f => BalancedComponents.solvePiece cap (vars f).card f
  | fuel+1, f =>
    match choose f k with
    | none => BalancedComponents.solvePiece cap (vars f).card f
    | some boundary => evaluatePlans (childPlans f boundary) (memoSolvePiece k cap fuel)

theorem memoSolvePiece_correct (k cap fuel : Nat) (f : Key) : memoSolvePiece k cap fuel f = true ↔ Sat f := by
  induction fuel generalizing f with
  | zero => exact BalancedComponents.solvePiece_correct cap _ f
  | succ fuel ih =>
    unfold memoSolvePiece
    cases found : choose f k with
    | none => exact BalancedComponents.solvePiece_correct cap _ f
    | some boundary =>
      rw [evaluatePlans_spec, sat_iff_childPlans f boundary]
      simp only [ih]

theorem memoSolvePiece_eq (k cap fuel : Nat) (f : Key) : memoSolvePiece k cap fuel f = solvePiece k cap fuel f :=
  Bool.eq_iff_iff.mpr ((memoSolvePiece_correct k cap fuel f).trans (solvePiece_correct k cap fuel f).symm)

def memoSolve (k cap : Nat) (f : Key) : Bool :=
  decide ((∅ : Row) ∉ f ∧
    ∀ side ∈ Components.blocks f, memoSolvePiece k cap side.card (Components.part f side) = true)

theorem memoSolve_eq (k cap : Nat) (f : Key) : memoSolve k cap f = solve k cap f := by
  apply Bool.eq_iff_iff.mpr
  simp only [memoSolve,solve,decide_eq_true_eq,memoSolvePiece_eq]

private theorem sum_biUnion_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (parts : α → Finset β) (charge : β → Nat) :
    (∑ a ∈ s.biUnion parts, charge a) ≤ ∑ i ∈ s, ∑ a ∈ parts i, charge a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s absent ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert absent]
    have union := Finset.sum_union_inter (s₁ := parts i) (s₂ := s.biUnion parts) (f := charge)
    omega

theorem childMenu_weight_le (f : Key) (boundary : Finset Nat) (charge : Key → Nat) :
    (∑ key ∈ childMenu f boundary, charge key) ≤
      ∑ bits ∈ boundary.powerset, ∑ S ∈ Components.blocks (residual f boundary bits),
        charge (Components.part (residual f boundary bits) S) := by
  calc
    _ ≤ ∑ branch ∈ childPlans f boundary, ∑ key ∈ branch, charge key :=
      sum_biUnion_le (childPlans f boundary) id charge
    _ ≤ ∑ bits ∈ legalBoundaryPhases f boundary, ∑ key ∈ phaseChildren f boundary bits, charge key := by
      apply Finset.sum_image_le_of_nonneg
      intro branch _
      exact Nat.zero_le _
    _ ≤ ∑ bits ∈ legalBoundaryPhases f boundary, ∑ S ∈ Components.blocks (residual f boundary bits),
          charge (Components.part (residual f boundary bits) S) := by
      apply Finset.sum_le_sum
      intro bits _
      apply Finset.sum_image_le_of_nonneg
      intro key _
      exact Nat.zero_le _
    _ ≤ _ := Finset.sum_le_sum_of_subset (fun _ h => (mem_legalBoundaryPhases.mp h).1)

def memoVisits (k : Nat) : Nat → Key → Nat
  | 0, _ => 1
  | fuel+1, f =>
    match choose f k with
    | none => 1
    | some boundary => 1 + ∑ key ∈ childMenu f boundary, memoVisits k fuel key

theorem memoVisits_le_visits (k fuel : Nat) (f : Key) : memoVisits k fuel f ≤ visits k fuel f := by
  induction fuel generalizing f with
  | zero => rfl
  | succ fuel ih =>
    unfold memoVisits visits
    cases found : choose f k with
    | none => rfl
    | some boundary =>
      apply Nat.add_le_add_left
      exact (Finset.sum_le_sum fun key _ => ih key).trans (childMenu_weight_le f boundary (visits k fuel))

theorem memoVisits_bound (k fuel : Nat) (f : Key) : memoVisits k fuel f ≤ max 1 ((vars f).card^(k+1)) :=
  (memoVisits_le_visits k fuel f).trans (visits_bound k fuel f)

end CanonicalResidual.BatchSeparators

#print axioms CanonicalResidual.BatchSeparators.memoSolvePiece_eq
#print axioms CanonicalResidual.BatchSeparators.memoSolve_eq
#print axioms CanonicalResidual.BatchSeparators.childMenu_weight_le
#print axioms CanonicalResidual.BatchSeparators.memoVisits_bound
