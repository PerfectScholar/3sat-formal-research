import ResidualHornSharedProductFactoredTransversalTriangleRankedMass

/-! A single affine equation through several independent regions can be
    restored by multiplying their two parity statistics. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseVolume (Query Bits Covered worlds mem_worlds)
open ConditionalMass (surviving)
open OverlapPeel (Uses)
open AffineRelativeBasis (holds_append)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods (linear)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (scopes scaffold rowSupport localState affine_closed ordinary_closed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (region_cover region_agree)
open TwoTerminal (mem_local)
open scoped BigOperators

local notation "extendBits" => AffineClauseVolume.extend

set_option maxRecDepth 20000
set_option maxHeartbeats 3600000

abbrev ParityProfile := (Nat × Nat) × Nat

def paritySign (b : Bool) : Int := if b then -1 else 1

private theorem parity_sign_add (a b : Bool) : paritySign (a+b) = paritySign a * paritySign b := by
  cases a <;> cases b <;> decide

private theorem parity_sign_sum {ι : Type} (is : Finset ι) (read : ι → Bool) :
    paritySign (∑ i ∈ is, read i) = ∏ i ∈ is, paritySign (read i) := by
  classical
  induction is using Finset.induction_on with
  | empty => rfl
  | insert i is fresh ih => rw [Finset.sum_insert fresh,Finset.prod_insert fresh,parity_sign_add,ih]

noncomputable def parityMoment {α : Type} (xs : Finset α) (bit : α → Bool) : Int :=
  ∑ a ∈ xs, paritySign (bit a)

theorem parity_character_count {α : Type} (xs : Finset α) (bit : α → Bool) (b : Bool) :
    (2 : Int) * (xs.filter fun a => bit a = b).card = (xs.card : Int) + paritySign b * parityMoment xs bit := by
  classical
  calc
    _ = ∑ a ∈ xs.filter (fun a => bit a = b), (2 : Int) := by simp [mul_comm]
    _ = ∑ a ∈ xs, if bit a = b then (2 : Int) else 0 := Finset.sum_filter ..
    _ = ∑ a ∈ xs, (1 + paritySign b * paritySign (bit a)) := by
      apply Finset.sum_congr rfl
      intro a _
      cases b <;> cases bit a <;> decide
    _ = _ := by simp [parityMoment,Finset.sum_add_distrib,Finset.mul_sum]

theorem component_card_and_moment {α : Type} (xs : Finset α) (bit : α → Bool) :
    let even := (xs.filter fun a => bit a = false).card
    let odd := (xs.filter fun a => bit a = true).card
    (xs.card : Int) = (even : Int) + odd ∧ parityMoment xs bit = (even : Int) - odd := by
  have e := parity_character_count xs bit false
  have o := parity_character_count xs bit true
  simp only [paritySign,ite_true,ite_false,Bool.false_eq_true,one_mul,neg_one_mul] at e o
  dsimp only
  exact ⟨by omega,by omega⟩

abbrev RegionCovered (q : Query) (vs : Names) : Prop :=
  ∀ v ∈ vs,∃ ns ∈ scopes q,v ∈ ns

def localParity (ns vs : Names) (a : Assignment) : Bool :=
  linear (vs.filter ns.contains) a

private theorem linear_regions {q : Query} {vs : Names} (covered : RegionCovered q vs) (a : Assignment) :
    linear vs a = ∑ ns : Part q, localParity ns.val vs a := by
  classical
  induction vs with
  | nil => simp [linear,localParity]
  | cons v rest ih =>
    obtain ⟨ns,hns,used⟩ := covered v List.mem_cons_self
    let i : Part q := ⟨ns,List.mem_toFinset.mpr hns⟩
    have unique {j : Part q} (live : v ∈ j.val) : j = i :=
      Subtype.ext (region_agree (List.mem_toFinset.mp j.property) hns live used)
    have single : (∑ j : Part q, if v ∈ j.val then a v else 0) = a v := by
      rw [Finset.sum_eq_single i]
      · simp [i,used]
      · intro j _ neq
        exact ite_eq_right (fun live => neq (unique live))
      · simp
    have restCovered : RegionCovered q rest := fun w hw => covered w (List.mem_cons_of_mem _ hw)
    calc
      _ = a v + linear rest a := rfl
      _ = (∑ j : Part q, if v ∈ j.val then a v else 0) + ∑ j : Part q, localParity j.val rest a := by
        rw [single,← ih restCovered]
      _ = ∑ j : Part q, localParity j.val (v::rest) a := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases present : v ∈ j.val <;> simp [localParity,linear,present]

private theorem factor_reads {q : Query} {s : Finset Nat} {ordinary : Bool}
    (affine : Covered s q.1) (uses : Uses s q.2) (live : XORSAT.Satisfiable q.1) (noEmpty : [] ∉ q.2)
    (a : ↥(counted ordinary q s)) (i : Part q) {v : Nat} (inPart : v ∈ i.val) :
    extendBits i.val.toFinset (((factorEquiv affine uses live noEmpty) a).2 i).val v = extendBits s a.val v := by
  have h := List.mem_toFinset.mpr inPart
  have inside := scope_inside affine uses (List.mem_toFinset.mp i.property) v inPart
  change extendBits i.val.toFinset (fun w => a.val ⟨w.val,
    scope_inside affine uses (List.mem_toFinset.mp i.property) w.val (List.mem_toFinset.mp w.property)⟩) v =
      extendBits s a.val v
  simp [AffineClauseVolume.extend,h,inside]

theorem factor_parity_moment {q : Query} {s : Finset Nat} {ordinary : Bool} {vs : Names}
    (affine : Covered s q.1) (uses : Uses s q.2) (live : XORSAT.Satisfiable q.1) (noEmpty : [] ∉ q.2)
    (covered : RegionCovered q vs) :
    parityMoment (counted ordinary q s) (fun a => linear vs (extendBits s a)) =
      (freeFactor q s : Int) *
        ∏ i : Part q, parityMoment (counted ordinary (localState q i.val) i.val.toFinset)
          (fun a => localParity i.val vs (extendBits i.val.toFinset a)) := by
  classical
  let E := factorEquiv (ordinary := ordinary) affine uses live noEmpty
  let g (i : Part q) (x : Local ordinary q i) := paritySign (localParity i.val vs (extendBits i.val.toFinset x.val))
  have moment (a : ↥(counted ordinary q s)) :
      paritySign (linear vs (extendBits s a.val)) = ∏ i, g i ((E a).2 i) := by
    rw [linear_regions covered,parity_sign_sum]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    exact (factor_reads affine uses live noEmpty a i
      (List.contains_iff_mem.mp (List.mem_filter.mp hv).2)).symm
  calc
    _ = ∑ a : ↥(counted ordinary q s), paritySign (linear vs (extendBits s a.val)) := by
      exact (Finset.sum_coe_sort (counted ordinary q s) (fun a =>
        paritySign (linear vs (extendBits s a)))).symm
    _ = ∑ p : (Free q s → Bool) × (∀ i : Part q, Local ordinary q i), ∏ i, g i (p.2 i) :=
      Fintype.sum_equiv E _ _ moment
    _ = (freeFactor q s : Int) * (∑ p : (∀ i : Part q, Local ordinary q i), ∏ i, g i (p i)) := by
      rw [Fintype.sum_prod_type]
      simp [freeFactor]
    _ = (freeFactor q s : Int) * (∏ i : Part q, ∑ x : Local ordinary q i,g i x) := by
      congr 1
      simpa only [Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (fun i : Part q => (Finset.univ : Finset (Local ordinary q i))) g).symm
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      exact Finset.sum_coe_sort (counted ordinary (localState q i.val) i.val.toFinset)
        (fun a => paritySign (localParity i.val vs (extendBits i.val.toFinset a)))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
