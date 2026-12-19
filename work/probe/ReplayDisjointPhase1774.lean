import ReplaySemanticPivotFactor1773
import ResidualDisjointPhaseProjection
import ResidualCNFPinHallIncidence
import ResidualSemanticPivotHallNative

namespace CanonicalResidual.SemanticPivotFactor.Replay

open Cslib.Logic.PL Finset
open ChoiceCapacity.HallCore (neighbors)
open ChoiceCapacity.Transversal.Deficit.HallProbe (colors)
open DisjointPhases (Separated PairIndex)

set_option maxHeartbeats 3900000
set_option maxRecDepth 19500

private def disjointCheck (p : BoundedPivot.Input) : Bool :=
  let banks := phases p
  ((banks.1 ++ banks.2).all fun r => r.length == 2) &&
    decide (DisjointPhases.names (banks.1 ++ banks.2)).Nodup &&
    decide (0 < banks.1.length) && decide (0 < banks.2.length)

private theorem checked {p : BoundedPivot.Input} (yes : disjointCheck p = true) :
    Separated (phases p) ∧ Nonempty (PairIndex (phases p)) := by
  simp only [disjointCheck,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨width,distinct⟩,l⟩,r⟩ := yes
  exact ⟨⟨width,distinct⟩,⟨⟨⟨0,l⟩,⟨0,r⟩⟩⟩⟩

private theorem allBlocked {f : CNF Nat}
    (yes : f.distinctVars.all (fun x => disjointCheck (f,x)) = true) : pick f = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro x used
  obtain ⟨shape,nonempty⟩ := checked (List.all_eq_true.mp yes x used)
  exact DisjointPhases.tryPivot_refuses shape nonempty

theorem seven_disjoint (x : Nat) (used : x ∈ (signed linearControl).distinctVars) :
    Separated (phases (signed linearControl,x)) ∧ Nonempty (PairIndex (phases (signed linearControl,x))) := by
  have yes : (signed linearControl).distinctVars.all (fun x => disjointCheck (signed linearControl,x)) = true := by
    decide +kernel
  exact checked (List.all_eq_true.mp yes x used)

private def sevenJob : CNFPinHall.Problem := (signed linearControl,[])

theorem seven_matching_empty : trimSigned linearControl = [] := by
  change CNFPinHall.trim sevenJob = []
  apply CNFPinHall.trim_empty_of_degrees sevenJob 3 (by decide)
  · decide +kernel
  · decide +kernel

theorem seven_covered : solveWithHall linearControl = some true := by
  have yes : withinThree linearControl = true := by decide +kernel
  rw [solveWithHall,ite_eq_left yes,seven_matching_empty]
  decide +kernel

def denseControl : CNF Nat :=
  [[(0,false),(1,true),(2,true)],[(3,true),(4,true),(5,true)],[(6,true),(7,true),(8,false)],
    [(0,true),(3,false),(6,true)],[(1,false),(4,true),(7,true)],[(2,true),(5,true),(8,true)],
    [(0,true),(4,false),(8,true)],[(1,true),(5,true),(6,false)],[(2,false),(3,true),(7,true)],
    [(0,true),(5,false),(7,false)],[(1,true),(3,true),(8,true)],[(2,true),(4,true),(6,true)]]

private def denseJob : CNFPinHall.Problem := (signed denseControl,[])

theorem twelve_matching_full : trimSigned denseControl = signed denseControl := by
  change CNFPinHall.trim denseJob = denseJob.1
  apply CNFPinHall.trim_full_of_dense_degrees denseJob 3 4 (by decide)
  · decide +kernel
  · decide +kernel

theorem twelve_disjoint : pick (signed denseControl) = none := by
  apply allBlocked
  decide +kernel

theorem twelve_unresolved : solveWithHall denseControl = none := by
  have fixed : step (signed denseControl) = signed denseControl := by simp [step,twelve_disjoint]
  have stable : prepare (signed denseControl) = signed denseControl := Function.iterate_fixed fixed _
  have originalWide : withinThree denseControl = true := by decide +kernel
  have signedWide : withinThree (signed denseControl) = true := by decide +kernel
  have notThin : thin (signed denseControl) = false := by decide +kernel
  simp [solveWithHall,twelve_matching_full,originalWide,solve,signedWide,stable,notThin]

theorem twelve_sat : denseControl.Satisfiable := ⟨fun _ => true,by decide +kernel⟩

end CanonicalResidual.SemanticPivotFactor.Replay
