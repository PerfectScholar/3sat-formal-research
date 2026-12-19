import ResidualProbeSharedSeedPairCoverRookEntry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookLayout.Examples

open TwinQuotient (WeightedQuery readWeight weightedWithin)

private def layout : Layout :=
  [(10,(5000,70000)),(11,(5000,80000)),(12,(6000,70000)),(13,(6000,90000)),(14,(7000,90000))]

private def graph₀ : Edges := [(10,11),(12,10),(12,13),(14,13)]

private def weights : Edges := [(10,10),(11,9),(12,9),(13,1),(14,5)]

private def query (budget : Nat) : WeightedQuery := ((graph₀,weights),budget)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private theorem checked : check graph₀ (dense layout) = true := by decide +kernel

private theorem graphCost :
    total weights (dense layout) = 34 := by decide +kernel

private theorem enough : weightedWithin (query 11) := by
  let cover : Finset Nat := {10,13}
  have hit : graph₀.all (fun e => decide (e.1 ∈ cover ∨ e.2 ∈ cover)) = true := by decide +kernel
  exact ⟨cover,fun e he => of_decide_eq_true (List.all_eq_true.mp hit e he),by decide +kernel⟩

private theorem pair_price {cover : Finset Nat} {a b : Nat}
    (distinct : a ≠ b) (ha : a ∈ cover) (hb : b ∈ cover) :
    readWeight weights a + readWeight weights b ≤ ∑ x ∈ cover, readWeight weights x := by
  have included : ({a,b} : Finset Nat) ⊆ cover :=
    Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
  have bound := Finset.sum_le_sum_of_subset (f := readWeight weights) included
  have fresh : a ∉ ({b} : Finset Nat) := fun h => distinct (Finset.mem_singleton.mp h)
  simpa [Finset.sum_insert fresh] using bound

theorem heaviest_forces_rematching {cover : Finset Nat} (hit : edgeCover graph₀ cover)
    (missing : 10 ∉ cover) : 18 ≤ ∑ x ∈ cover, readWeight weights x := by
  have a := (hit (10,11) (by decide +kernel)).resolve_left missing
  have b := (hit (12,10) (by decide +kernel)).resolve_right missing
  have bound := pair_price (a := 11) (b := 12) (by decide) a b
  have prices : readWeight weights 11 + readWeight weights 12 = 18 := by decide +kernel
  exact prices ▸ bound

private theorem tooLow : ¬ weightedWithin (query 10) := by
  rintro ⟨cover,hit,budget⟩
  change edgeCover graph₀ cover at hit
  change (∑ x ∈ cover, readWeight weights x) ≤ 10 at budget
  by_cases heavy : 10 ∈ cover
  · rcases hit (14,13) (by decide +kernel) with left | right
    · have bound := pair_price (a := 10) (b := 14) (by decide) heavy left
      have costs : readWeight weights 10 + readWeight weights 14 = 15 := by decide +kernel
      rw [costs] at bound
      omega
    · have bound := pair_price (a := 10) (b := 13) (by decide) heavy right
      have costs : readWeight weights 10 + readWeight weights 13 = 11 := by decide +kernel
      rw [costs] at bound
      omega
  · have bound := heaviest_forces_rematching hit heavy
    omega

private theorem returned (budget : Nat) : ∃ b, solve (query budget) layout = some b := by
  have available : (solve (query budget) layout).isSome = true := by
    simp only [solve,decideDense]
    change (if check graph₀ (dense layout) then some _ else none).isSome = true
    simp only [checked,ite_true,Option.isSome_some]
  cases h : solve (query budget) layout with
  | none => simp [h] at available
  | some b => exact ⟨b,rfl⟩

theorem solve_accepts : solve (query 11) layout = some true := by
  obtain ⟨b,out⟩ := returned 11
  rw [(solve_exact out).mpr enough] at out
  exact out

theorem solve_rejects : solve (query 10) layout = some false := by
  obtain ⟨b,out⟩ := returned 10
  have no : b = false := Bool.eq_false_iff.mpr (fun yes => tooLow ((solve_exact out).mp yes))
  simpa only [no] using out

theorem best_reassigns : optimum weights (dense layout) = 23 := by
  have fits : decide (total weights (dense layout) ≤ optimum weights (dense layout) + 11) = true := by
    have eval := solve_accepts
    change (if check graph₀ (dense layout) then
      some (decide (total weights (dense layout) ≤ optimum weights (dense layout) + 11))
      else none) = some true at eval
    simpa only [checked,ite_true,Option.some.injEq] using eval
  have refuses : decide (total weights (dense layout) ≤ optimum weights (dense layout) + 10) = false := by
    have eval := solve_rejects
    change (if check graph₀ (dense layout) then
      some (decide (total weights (dense layout) ≤ optimum weights (dense layout) + 10))
      else none) = some false at eval
    simpa only [checked,ite_true,Option.some.injEq] using eval
  rw [decide_eq_true_eq,graphCost] at fits
  have no := of_decide_eq_false refuses
  rw [graphCost] at no
  omega

theorem rejects_missing_conflict :
    solve (((graph₀.filter fun e => e != (10,11)),weights),11) layout = none := by
  have falseCheck : check (graph₀.filter fun e => e != (10,11)) (dense layout) = false := by decide +kernel
  simp [solve,decideDense,falseCheck]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookLayout.Examples
