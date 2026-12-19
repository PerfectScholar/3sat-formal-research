import ResidualRegionalSupport

/-! Eliminate each shadow region by an exact CNF on its own boundary. -/
namespace CanonicalResidual.BatchSeparators

open scoped BigOperators

def profile (scope : Finset Nat) (a : Nat → Bool) : Finset Nat :=
  scope.filter fun v => a v = true

theorem profile_subset (scope : Finset Nat) (a : Nat → Bool) : profile scope a ⊆ scope :=
  Finset.filter_subset _ _

theorem bit_profile {scope : Finset Nat} {v : Nat} (on : v ∈ scope) (a : Nat → Bool) :
    decide (v ∈ profile scope a) = a v := by
  cases h : a v <;> simp [profile,on,h]

def rejectingRow (scope bits : Finset Nat) : Row :=
  scope.image fun v => (v, !decide (v ∈ bits))

theorem rejectingRow_true_iff {scope bits : Finset Nat} (allowed : bits ⊆ scope) (a : Nat → Bool) :
    (∃ l ∈ rejectingRow scope bits, a l.1 = l.2) ↔ bits ≠ profile scope a := by
  constructor
  · rintro ⟨l,found,hit⟩ equal
    obtain ⟨v,on,rfl⟩ := Finset.mem_image.mp found
    rw [equal, bit_profile on a] at hit
    cases h : a v <;> simp [h] at hit
  · intro different
    by_contra absent
    apply different
    ext v
    by_cases on : v ∈ scope
    · have same : a v = decide (v ∈ bits) := by
        have never : a v ≠ !decide (v ∈ bits) := fun hit =>
          absent ⟨(v,!decide (v ∈ bits)),Finset.mem_image.mpr ⟨v,on,rfl⟩,hit⟩
        cases hv : a v <;> cases vb : (decide (v ∈ bits) : Bool) <;> simp_all
      rw [← bit_profile on a] at same
      exact decide_eq_decide.mp same.symm
    · have notInBits : v ∉ bits := fun present => on (allowed present)
      have notInProfile : v ∉ profile scope a := fun present => on (profile_subset scope a present)
      simp [notInBits,notInProfile]

def regionSummary (solve : Key → Bool) (f : Key) (boundary side : Finset Nat) : Key :=
  let scope := regionalBoundary f boundary side
  (scope.powerset.filter fun bits => solve (regionalResidual f boundary bits side) = false).image
    (rejectingRow scope)

theorem regionalResidual_profile (f : Key) (boundary side : Finset Nat) (a : Nat → Bool) :
    regionalResidual f boundary (profile boundary a) side =
      regionalResidual f boundary (profile (regionalBoundary f boundary side) a) side := by
  apply residual_eq_of_agrees_on_support
  intro v used
  have on : v ∈ regionalBoundary f boundary side := used
  simp [profile,on,(Finset.mem_inter.mp used).2]

theorem regionSummary_holds (solve : Key → Bool) (f : Key) (boundary side : Finset Nat) (a : Nat → Bool) :
    Holds a (regionSummary solve f boundary side) ↔ solve (regionalResidual f boundary (profile boundary a) side) = true := by
  let scope := regionalBoundary f boundary side
  rw [regionalResidual_profile]
  constructor
  · intro holds
    apply Bool.eq_true_of_not_eq_false
    intro rejected
    have emitted : rejectingRow scope (profile scope a) ∈ regionSummary solve f boundary side :=
      Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (profile_subset scope a),rejected⟩,rfl⟩
    exact (rejectingRow_true_iff (profile_subset scope a) a).mp (holds _ emitted) rfl
  · intro accepted r hr
    obtain ⟨bits,seen,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨allowed,rejected⟩ := Finset.mem_filter.mp seen
    apply (rejectingRow_true_iff (Finset.mem_powerset.mp allowed) a).mpr
    intro equal
    change solve (regionalResidual f boundary bits side) = false at rejected
    rw [equal,accepted] at rejected
    contradiction

def regionalProjection (solve : Key → Bool) (f : Key) (boundary : Finset Nat) : Key :=
  boundaryRows f boundary ∪ (Components.blocks (shadow f boundary)).biUnion (regionSummary solve f boundary)

theorem holds_regionalProjection_iff (solve : Key → Bool) (f : Key) (boundary : Finset Nat) (a : Nat → Bool) :
    Holds a (regionalProjection solve f boundary) ↔ Holds a (boundaryRows f boundary) ∧
      ∀ side ∈ Components.blocks (shadow f boundary), solve (regionalResidual f boundary (profile boundary a) side) = true := by
  constructor
  · intro all
    exact ⟨fun r hr => all r (Finset.mem_union_left _ hr),fun side listed =>
      (regionSummary_holds solve f boundary side a).mp fun r hr =>
        all r (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨side,listed,hr⟩))⟩
  · rintro ⟨inside,regions⟩ r hr
    rcases Finset.mem_union.mp hr with core | emitted
    · exact inside r core
    · obtain ⟨side,listed,present⟩ := Finset.mem_biUnion.mp emitted
      exact (regionSummary_holds solve f boundary side a).mpr (regions side listed) r present

private theorem boundaryRows_agreement (f : Key) (boundary : Finset Nat) (a : Nat → Bool) :
    Holds a (boundaryRows f boundary) ↔ Holds (fun v => decide (v ∈ profile boundary a)) (boundaryRows f boundary) := by
  have agrees (r : Row) (hr : r ∈ boundaryRows f boundary) (l : Nat × Bool) (hl : l ∈ r) :=
    bit_profile ((Finset.mem_filter.mp hr).2 l hl) a
  constructor <;> intro good r hr <;> obtain ⟨l,used,hit⟩ := good r hr
  · exact ⟨l,used,(agrees r hr l used).trans hit⟩
  · exact ⟨l,used,(agrees r hr l used).symm.trans hit⟩

theorem regionalProjection_exact (solve : Key → Bool) (f : Key) (boundary : Finset Nat)
    (exactLocal : ∀ side ∈ Components.blocks (shadow f boundary),
      ∀ bits ∈ (regionalBoundary f boundary side).powerset,
        solve (regionalResidual f boundary bits side) = true ↔ Sat (regionalResidual f boundary bits side))
    (a : Nat → Bool) : Holds a (regionalProjection solve f boundary) ↔ Sat (residual f boundary (profile boundary a)) := by
  rw [holds_regionalProjection_iff,sat_residual_iff_regions,no_empty_residual_iff,← boundaryRows_agreement]
  refine and_congr_right fun _ => ?_
  apply forall_congr'
  intro side
  apply imp_congr_right
  intro listed
  rw [regionalResidual_profile]
  exact exactLocal side listed _ (Finset.mem_powerset.mpr (profile_subset _ a))

theorem regionalProjection_sat (solve : Key → Bool) (f : Key) (boundary : Finset Nat)
    (exactLocal : ∀ side ∈ Components.blocks (shadow f boundary),
      ∀ bits ∈ (regionalBoundary f boundary side).powerset,
        solve (regionalResidual f boundary bits side) = true ↔ Sat (regionalResidual f boundary bits side)) :
    Sat (regionalProjection solve f boundary) ↔ Sat f := by
  rw [sat_iff_assignments f boundary]
  constructor
  · rintro ⟨a,model⟩
    exact ⟨profile boundary a,Finset.mem_powerset.mpr (profile_subset boundary a),
      (regionalProjection_exact solve f boundary exactLocal a).mp model⟩
  · rintro ⟨bits,allowed,model⟩
    let a (v : Nat) : Bool := decide (v ∈ bits)
    have same : profile boundary a = bits := by
      ext v
      simp only [profile,Finset.mem_filter,a,decide_eq_true_eq]
      exact ⟨And.right,fun used => ⟨Finset.mem_powerset.mp allowed used,used⟩⟩
    exact ⟨a,(regionalProjection_exact solve f boundary exactLocal a).mpr (same.symm ▸ model)⟩

def regionalPhaseCount (f : Key) (boundary : Finset Nat) : Nat :=
  ∑ side ∈ Components.blocks (shadow f boundary), 2^(regionalBoundary f boundary side).card

theorem regionalPhaseCount_le (f : Key) (boundary : Finset Nat) (width : Nat)
    (small : ∀ side ∈ Components.blocks (shadow f boundary), (regionalBoundary f boundary side).card ≤ width) :
    regionalPhaseCount f boundary ≤ (Components.blocks (shadow f boundary)).card * 2^width := by
  unfold regionalPhaseCount
  apply Finset.sum_le_card_nsmul
  exact fun side listed => Nat.pow_le_pow_right (by decide) (small side listed)

theorem regionalProjection_card (solve : Key → Bool) (f : Key) (boundary : Finset Nat) :
    (regionalProjection solve f boundary).card ≤ (boundaryRows f boundary).card + regionalPhaseCount f boundary := by
  unfold regionalProjection regionalPhaseCount
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_biUnion_le.trans ?_) _)
  apply Finset.sum_le_sum
  intro side _
  unfold regionSummary
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_powerset _))

theorem regionalProjection_binary (solve : Key → Bool) (f : Key) (boundary : Finset Nat)
    (core : ∀ r ∈ boundaryRows f boundary, r.card ≤ 2)
    (scopes : ∀ side ∈ Components.blocks (shadow f boundary), (regionalBoundary f boundary side).card ≤ 2) :
    ∀ r ∈ regionalProjection solve f boundary, r.card ≤ 2 := by
  intro r present
  rcases Finset.mem_union.mp present with inside | emitted
  · exact core r inside
  · obtain ⟨side,listed,found⟩ := Finset.mem_biUnion.mp emitted
    obtain ⟨bits,_,rfl⟩ := Finset.mem_image.mp found
    exact Finset.card_image_le.trans (scopes side listed)

end CanonicalResidual.BatchSeparators

#print axioms CanonicalResidual.BatchSeparators.regionalProjection_exact
#print axioms CanonicalResidual.BatchSeparators.regionalProjection_sat
#print axioms CanonicalResidual.BatchSeparators.regionalProjection_card
#print axioms CanonicalResidual.BatchSeparators.regionalProjection_binary
