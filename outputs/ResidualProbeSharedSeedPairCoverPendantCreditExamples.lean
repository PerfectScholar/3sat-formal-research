import ResidualProbeSharedSeedPairCoverPendantCreditEntry
import ResidualProbeSharedSeedPairCoverAdditiveCoverage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.PendantCredit.Examples

open Function
open TwinQuotient (WeightedQuery readWeight)
open CoverPlateau (score LocalMin need inner)

private def bowtie : Edges := [(0,1),(0,2),(0,3),(0,4),(1,2),(3,4)]
private def fused : Edges := bowtie ++ [(1,3)]
private def inside : List Nat := [1,2]
private def exterior : Edges := [(0,3),(0,4),(3,4)]
private def weights (root : Nat) : Edges := [(0,root),(1,2),(2,5),(3,4),(4,4)]
private def input (root budget : Nat) : WeightedQuery := ((bowtie,weights root),budget)
private def expected : Offer := ((0,inside),(2,7))

set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

private theorem inside_price (root : Nat) :
    LocalMin bowtie (weights root) inside ∅ 2 ∧
    LocalMin bowtie (weights root) inside (need bowtie inside 0).toFinset 7 := by
  have edges : inner bowtie inside = [(1,2)] := by decide +kernel
  have pins : (need bowtie inside 0).toFinset = ({1,2} : Finset Nat) := by decide +kernel
  have low : score (weights root) ({1} : Finset Nat) = 2 := by simp [score,weights,readWeight]
  have high : score (weights root) ({1,2} : Finset Nat) = 7 := by
    simp [score,Finset.sum_insert,weights,readWeight]
  have one : ({1} : Finset Nat) ⊆ inside.toFinset := by decide +kernel
  have both : inside.toFinset = ({1,2} : Finset Nat) := by decide +kernel
  constructor
  · refine ⟨⟨{1},⟨one,Finset.empty_subset _,?_⟩,low⟩,?_⟩
    · rw [edges]
      intro e he
      have eq := List.mem_singleton.mp he
      subst e
      exact .inl (Finset.mem_singleton_self _)
    · intro s hs
      have hit := hs.2.2 (1,2) (by rw [edges]; simp)
      rcases hit with x | y
      · exact low.symm ▸ (Finset.sum_le_sum_of_subset (f := readWeight (weights root))
          (Finset.singleton_subset_iff.mpr x))
      · have ge : readWeight (weights root) 2 ≤ score (weights root) s := by
          simpa [score] using (Finset.sum_le_sum_of_subset (f := readWeight (weights root))
            (Finset.singleton_subset_iff.mpr y))
        have value : readWeight (weights root) 2 = 5 := by simp [weights,readWeight]
        omega
  · rw [pins]
    refine ⟨⟨{1,2},⟨by rw [both],Finset.Subset.rfl,?_⟩,high⟩,?_⟩
    · rw [edges]
      intro e he
      have eq := List.mem_singleton.mp he
      subst e
      exact .inl (by simp)
    · intro s hs
      exact high.symm ▸ Finset.sum_le_sum_of_subset hs.2.1

private theorem local_unique {g w : Edges} {xs : List Nat} {forced : Finset Nat} {a b : Nat}
    (first : LocalMin g w xs forced a) (second : LocalMin g w xs forced b) : a = b := by
  obtain ⟨x,hx,eqX⟩ := first.exists_cover
  obtain ⟨y,hy,eqY⟩ := second.exists_cover
  exact Nat.le_antisymm (eqY ▸ first.lower y hy) (eqX ▸ second.lower x hx)

theorem summary_prices (root budget : Nat) : summarize (input root budget) 0 inside = some expected := by
  have boundary : CoverPlateau.ports bowtie inside = [0] := by decide +kernel
  have ready : (RookNestedCut.compile (inner bowtie inside)).isSome = true := by decide +kernel
  cases found : RookNestedCut.compile (inner bowtie inside) with
  | none => simp [found] at ready
  | some ps =>
    let o := pricePlan (input root budget) 0 inside ps
    have built : summarize (input root budget) 0 inside = some o := by
      change (if CoverPlateau.ports bowtie inside == [0] then
        (RookNestedCut.compile (inner bowtie inside)).map (pricePlan (input root budget) 0 inside) else none) = some o
      simp [boundary,found,o]
    obtain ⟨_,_,low,high⟩ := summarize_exact built
    have lowEq : o.2.1 = 2 := local_unique low (inside_price root).1
    have highEq : o.2.2 = 7 := local_unique high (inside_price root).2
    rw [built]
    exact congrArg some (Prod.ext rfl (Prod.ext lowEq highEq))

theorem automatic_offer (root budget : Nat) : discover (input root budget) = some expected := by
  have scan : vertices bowtie = [0,1,2,3,4] := by decide +kernel
  have pieces : regions bowtie 0 = [inside,[3,4]] := by decide +kernel
  have first : atRoot (input root budget) 0 = some expected := by
    change (regions bowtie 0).findSome? (summarize (input root budget) 0) = _
    rw [pieces]
    simp [summary_prices]
  change (vertices bowtie).findSome? (atRoot (input root budget)) = _
  rw [scan]
  simp [first]

theorem leaf_scan_fixed (root budget : Nat) : LeafCredit.reduce (input root budget) = some (input root budget) := by
  have none : LeafCredit.findLeaf bowtie = none := by decide +kernel
  have unchanged : LeafCredit.step (some (input root budget)) = some (input root budget) := by
    change (LeafCredit.findLeaf bowtie).elim (some (input root budget)) (LeafCredit.takeStep (input root budget)) = _
    rw [none]
    rfl
  have all (n : Nat) : LeafCredit.step^[n] (some (input root budget)) = some (input root budget) := by
    induction n with
    | zero => rfl
    | succ n ih => simpa only [Function.iterate_succ_apply',ih] using unchanged
  exact all _

theorem lower_root_step :
    step (some (input 3 9)) = some ((exterior,weights 0),4) := by
  simp only [step,Option.bind_some,automatic_offer,Option.elim_some]
  decide +kernel

theorem higher_root_step :
    step (some (input 10 15)) = some ((exterior,weights 5),8) := by
  simp only [step,Option.bind_some,automatic_offer,Option.elim_some]
  decide +kernel

theorem lower_root_reference : CoverAdditive.whole 5 (input 3 9) = some true ∧
    CoverAdditive.whole 5 (input 3 8) = some false := by decide +kernel

theorem higher_root_reference : CoverAdditive.whole 5 (input 10 15) = some true ∧
    CoverAdditive.whole 5 (input 10 14) = some false := by decide +kernel

theorem second_port_refused (root budget : Nat) : summarize ((fused,weights root),budget) 0 inside = none := by
  apply summarize_none.mpr
  apply Or.inl
  change CoverPlateau.ports fused inside ≠ [0]
  decide +kernel

theorem leaf_special_case (q : WeightedQuery) (v u : Nat) :
    contract q [v] u 0 (readWeight q.1.2 v) = LeafCredit.eraseLeaf q v u := by
  simp [contract,payment,discount,LeafCredit.eraseLeaf,LeafCredit.payment]

theorem stacked_credit (weight first second : Nat) :
    min first weight + min second (weight-min first weight) = min (first+second) weight := by
  by_cases fits : first ≤ weight
  · rw [Nat.min_eq_left fits]
    by_cases rest : second ≤ weight-first
    · rw [Nat.min_eq_left rest,Nat.min_eq_left (show first+second ≤ weight by omega)]
    · rw [Nat.min_eq_right (show weight-first ≤ second by omega),
        Nat.min_eq_right (show weight ≤ first+second by omega)]
      omega
  · rw [Nat.min_eq_right (show weight ≤ first by omega),
      Nat.min_eq_right (show weight ≤ first+second by omega)]
    simp

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.PendantCredit.Examples
