import ResidualSignedChoiceHallPairedDemand
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! At two required slots per remaining variable, coverage forces disjoint full pairs. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient

open scoped BigOperators

variable {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]

def PairLayout (required : Finset K) (opts : I → Bool → Finset K) (sign : I → Bool) : Prop :=
  (∀ i,(opts i (sign i)).card = 2 ∧ opts i (sign i) ⊆ required) ∧
    Set.univ.PairwiseDisjoint (fun i => opts i (sign i))

omit [DecidableEq I] in
theorem saturation_forces_layout {required : Finset K} {opts : I → Bool → Finset K} {sign : I → Bool}
    (size : required.card = 2 * Fintype.card I) (cap : ∀ i b,(opts i b).card ≤ 2)
    (covered : Covers required (fun i => opts i (sign i))) : PairLayout required opts sign := by
  let edge (i : I) := opts i (sign i)
  let rows := (Finset.univ : Finset I).biUnion edge
  let incidents := (Finset.univ : Finset I).sigma (fun i => edge i)
  let endpoint (p : Σ _ : I,K) : K := p.2
  have projections : incidents.image endpoint = rows := by
    ext v
    constructor
    · rintro used
      obtain ⟨⟨i,w⟩,there,rfl⟩ := Finset.mem_image.mp used
      have inEdge := (Finset.mem_sigma.mp there).2
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,inEdge⟩
    · rintro used
      obtain ⟨i,there,hit⟩ := Finset.mem_biUnion.mp used
      exact Finset.mem_image.mpr ⟨⟨i,v⟩,Finset.mem_sigma.mpr ⟨there,hit⟩,rfl⟩
  have rho : required ⊆ rows := fun v needed => by
    obtain ⟨i,chosen⟩ := covered v needed
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,chosen⟩
  have lower := Finset.card_le_card rho
  have middle : rows.card ≤ incidents.card := by rw [← projections]; exact Finset.card_image_le
  have upper : incidents.card ≤ 2 * Fintype.card I := by
    rw [Finset.card_sigma]
    calc
      ∑ i : I,(edge i).card ≤ ∑ _i : I,2 := Finset.sum_le_sum fun i _ => cap i _
      _ = 2 * Fintype.card I := by simp [Nat.mul_comm]
  have rowsEq : rows = required := (Finset.eq_of_subset_of_card_le rho (by omega)).symm
  have incidentCount : incidents.card = 2 * Fintype.card I := le_antisymm upper (by omega)
  have exactCount : ∑ i : I,(edge i).card = ∑ _i : I,2 := by
    calc
      ∑ i : I,(edge i).card = incidents.card := (Finset.card_sigma _ _).symm
      _ = 2 * Fintype.card I := incidentCount
      _ = ∑ _i : I,2 := by simp [Nat.mul_comm]
  have full (i : I) : (edge i).card = 2 := by
    by_contra unequal
    have less : (edge i).card < 2 := lt_of_le_of_ne (cap i _) unequal
    have sumStrict := Finset.sum_lt_sum (fun j (_ : j ∈ (Finset.univ : Finset I)) => cap j (sign j))
      ⟨i,Finset.mem_univ _,less⟩
    exact (Nat.ne_of_lt sumStrict) exactCount
  have distinct : Set.InjOn endpoint incidents := Finset.injOn_of_card_image_eq (by rw [projections]; omega)
  refine ⟨fun i => ⟨full i,fun w hit => rowsEq ▸ Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hit⟩⟩,?_⟩
  intro i _ j _ apart
  change Disjoint (edge i) (edge j)
  rw [Finset.disjoint_left]
  intro v left right
  have eq := distinct (x₁ := ⟨i,v⟩) (x₂ := ⟨j,v⟩)
    (Finset.mem_sigma.mpr ⟨Finset.mem_univ _,left⟩) (Finset.mem_sigma.mpr ⟨Finset.mem_univ _,right⟩) rfl
  exact apart (congrArg Sigma.fst eq)

theorem layout_gives_allocation {required : Finset K} {opts : I → Bool → Finset K} {sign : I → Bool}
    (size : required.card = 2 * Fintype.card I) (layout : PairLayout required opts sign) :
    ∃ pick : I → K, Function.Injective pick ∧ (∀ i,pick i ∈ opts i (sign i)) ∧
      Covers required (fun i => opts i (sign i)) := by
  classical
  let rows := (Finset.univ : Finset I).biUnion (fun i => opts i (sign i))
  have sub : rows ⊆ required := by
    intro v hit
    obtain ⟨i,_,used⟩ := Finset.mem_biUnion.mp hit
    exact (layout.1 i).2 used
  have exact : rows.card = required.card := by
    unfold rows
    rw [Finset.card_biUnion (s := Finset.univ) (by simpa using layout.2),size]
    simp [fun i => (layout.1 i).1,Nat.mul_comm]
  have equal := Finset.eq_of_subset_of_card_le sub exact.ge
  have anySlot (i : I) : ∃ k,k ∈ opts i (sign i) := Finset.card_pos.mp (by rw [(layout.1 i).1]; decide)
  choose pick offered using anySlot
  refine ⟨pick,fun i j same => ?_,offered,fun v needed => ?_⟩
  · by_contra apart
    exact (Finset.disjoint_left.mp (layout.2 trivial trivial apart)) (offered i) (same.symm ▸ offered j)
  · obtain ⟨i,_,used⟩ := Finset.mem_biUnion.mp (equal.symm ▸ needed)
    exact ⟨i,used⟩

theorem saturation_exact {required : Finset K} {opts : I → Bool → Finset K}
    (size : required.card = 2 * Fintype.card I) (cap : ∀ i b,(opts i b).card ≤ 2) :
    Feasible required opts ↔ ∃ sign : I → Bool, PairLayout required opts sign := by
  constructor
  · rintro ⟨sign,_,_,_,covered⟩
    exact ⟨sign,saturation_forces_layout size cap covered⟩
  · rintro ⟨sign,layout⟩
    obtain ⟨pick,inj,offered,covered⟩ := layout_gives_allocation size layout
    exact ⟨sign,pick,inj,offered,covered⟩

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient
