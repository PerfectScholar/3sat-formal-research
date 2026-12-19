import ResidualAffineCoverGuardTrailPath

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.Path

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open Linear (Pins)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (relative make)

set_option maxRecDepth 11900
set_option maxHeartbeats 1900000

def cut (j : Nat) : Assignment :=
  fun v => decide (v ≠ 0 ∧ v % 2 = 0 ∧ v < link j)

private theorem cut_at_zero (j : Nat) : cut j 0 = false := by simp [cut]

private theorem cut_at_pad (j i : Nat) : cut j (pad i) = false := by
  have odd : pad i % 2 ≠ 0 := by unfold pad; omega
  simp [cut,odd]

private theorem cut_at_link (j i : Nat) : cut j (link i) = decide (i < j) := by
  have positive : link i ≠ 0 := by simp [link]
  have even : link i % 2 = 0 := by unfold link; omega
  have before : link i < link j ↔ i < j := by unfold link; omega
  simp [cut,positive,even,before]

theorem relative_cut_pad (j i : Nat) : relative (cut j) (pad i) = false := by
  simp [relative,cut_at_pad,cut_at_zero]

theorem relative_cut_link (j i : Nat) : relative (cut j) (link i) = decide (i < j) := by
  simp [relative,cut_at_link,cut_at_zero]

theorem cut_in_seed (t j : Nat) : (seed t).Holds (cut j) := by
  unfold seed
  apply (pinList_exact ..).mpr
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact relative_cut_pad j i

theorem row_at_cut {t i j : Nat} (hi : i < t+2) (hj : j < t+2) :
    (rowAt t i).eval (relative (cut j)) = decide (i ≠ j) := by
  apply Bool.eq_iff_iff.mpr
  by_cases first : i = 0
  · simp [rowAt,first,relative_cut_pad,relative_cut_link]; omega
  · by_cases middle : i ≤ t
    · simp [rowAt,first,middle,relative_cut_pad,relative_cut_link]; omega
    · simp [rowAt,first,middle,relative_cut_pad,relative_cut_link]; omega

theorem row_inj_on {t i j : Nat} (hi : i < t+2) (hj : j < t+2)
    (same : rowAt t i = rowAt t j) : i = j := by
  have evaluated := congrArg (Clause.eval (relative (cut i))) same
  rw [row_at_cut hi hi,row_at_cut hj hi] at evaluated
  by_contra diff
  simp [Ne.symm diff] at evaluated

theorem chain_distinct (t : Nat) : (chain t).Nodup := by
  rw [chain,List.nodup_iff_pairwise_ne,List.pairwise_map]
  have apart := (List.nodup_iff_pairwise_ne.mp (List.nodup_range (n := t+2)))
  apply apart.imp_of_mem
  intro i j hi hj neq sameness
  exact neq (row_inj_on (List.mem_range.mp hi) (List.mem_range.mp hj) sameness)

theorem every_refutation_uses_chain {t : Nat} {trace : CNF Nat}
    (found : RefutationTrace (chain t) (seed t) trace) : chain t ⊆ trace := by
  classical
  intro c hc
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
  have small := List.mem_range.mp hj
  obtain ⟨r,hr,off⟩ := found.refutes (cut j) (cut_in_seed t j)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (found.included hr)
  have upset := (make_false_iff (chain_shape t _ (found.included hr)) _).mp off
  rw [row_at_cut (List.mem_range.mp hi) small] at upset
  have same : i = j := by
    by_contra ne
    simp [ne] at upset
  simpa [same] using hr

theorem refutation_length_exact {t : Nat} {trace : CNF Nat}
    (found : RefutationTrace (chain t) (seed t) trace) : trace.length = t+2 := by
  classical
  have same : trace.toFinset = (chain t).toFinset := by
    ext r
    exact List.mem_toFinset.trans ⟨fun h => List.mem_toFinset.mpr (found.included h),
      fun h => every_refutation_uses_chain found (List.mem_toFinset.mp h)⟩
  have counts := congrArg Finset.card same
  rw [List.toFinset_card_of_nodup found.distinct,List.toFinset_card_of_nodup (chain_distinct t)] at counts
  simpa only [chain,List.length_map,List.length_range] using counts

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.Path
