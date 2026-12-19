import ResidualGuardSupportFoldingNative
import ResidualGuardSupportPackingExamples

namespace CanonicalResidual.GuardSupport.Folding

open Cslib.Logic.PL
open Packing (Within)

theorem triangle_solved : reduce Packing.triangle = ([], 2) := by decide +kernel

theorem sixCycle_solved : reduce Packing.sixCycle = ([], 3) := by decide +kernel

theorem triangle_budget (k : Nat) : Within Packing.triangle k ↔ 2 ≤ k := by
  have exactRun : WithinState (reduce Packing.triangle) k ↔ Within Packing.triangle k :=
    rounds_exact Packing.triangle Packing.triangle.length k
  rw [triangle_solved] at exactRun
  exact exactRun.symm.trans ⟨fun ⟨_, _, cost⟩ => by omega,
    fun h => ⟨∅,by simp [Covers],by simpa using h⟩⟩

theorem sixCycle_budget (k : Nat) : Within Packing.sixCycle k ↔ 3 ≤ k := by
  have exactRun : WithinState (reduce Packing.sixCycle) k ↔ Within Packing.sixCycle k :=
    rounds_exact Packing.sixCycle Packing.sixCycle.length k
  rw [sixCycle_solved] at exactRun
  exact exactRun.symm.trans ⟨fun ⟨_, _, cost⟩ => by omega,
    fun h => ⟨∅,by simp [Covers],by simpa using h⟩⟩

def implicationRing : CNF Nat := [[(0,false),(1,true)],[(1,false),(2,true)],[(2,false),(0,true)]]

theorem implicationRing_previously_open : Packing.probeThree implicationRing = none := by decide +kernel

theorem implicationRing_solved : probeThree implicationRing = some true := by
  rw [probeThree, implicationRing_previously_open]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
theorem fourSigns_still_open : probeThree Packing.fourSigns = none := by
  let f := (prepareThree Packing.fourSigns).1
  have noFold : choose f = none := by decide +kernel
  have noBatch : Packing.choose f = none := by decide +kernel
  have fixed : advance (start f) = start f := by simp [advance, pickStep_as_choose, start, noFold, noBatch]
  rw [probeThree, Packing.fourSigns_reports_unknown]
  change answer (reduce f) (prepareThree Packing.fourSigns).2 = none
  rw [reduce, rounds, Function.iterate_fixed fixed]
  decide +kernel

def invalidPivot : Pivot (Literal Nat) := ((0,true),(1,true),(2,true))

def extraOccurrence : CNF Nat :=
  [[(0,true),(1,true)],[(0,true),(2,true)],[(0,true),(3,true)],[(1,true)],[(2,true)]]

theorem extraOccurrence_refused : admissible extraOccurrence invalidPivot = false := by decide +kernel

theorem extraOccurrence_changes_answer : Within (fold extraOccurrence invalidPivot) 1 ∧
    ¬ Within extraOccurrence 2 := by
  constructor
  · exact ⟨{(1,true)}, (scan_exact (fold extraOccurrence invalidPivot) [(1,true)]).mp (by decide +kernel), by decide⟩
  · rintro ⟨s, hit, cap⟩
    obtain ⟨p, used, marked⟩ := hit [(1,true)] (by simp [extraOccurrence])
    obtain ⟨q, used', marked'⟩ := hit [(2,true)] (by simp [extraOccurrence])
    have e₁ := List.mem_singleton.mp used
    have e₂ := List.mem_singleton.mp used'
    have contained : ({(1,true),(2,true)} : Finset (Literal Nat)) ⊆ s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact e₁ ▸ marked
      · exact e₂ ▸ marked'
    have count : ({(1,true),(2,true)} : Finset (Literal Nat)).card = 2 := by decide +kernel
    have same := Finset.eq_of_subset_of_card_le contained (count.symm ▸ cap)
    obtain ⟨z, lies, found⟩ := hit [(0,true),(3,true)] (by simp [extraOccurrence])
    rw [← same] at found
    rcases List.mem_cons.mp lies with rfl | tail
    · simp at found
    · have same := List.mem_singleton.mp tail
      rw [same] at found
      simp at found

end CanonicalResidual.GuardSupport.Folding

#print axioms CanonicalResidual.GuardSupport.Folding.implicationRing_solved
#print axioms CanonicalResidual.GuardSupport.Folding.extraOccurrence_changes_answer
