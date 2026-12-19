import ResidualCNFParityEliminationMatchingComponentHallNative
import ResidualCNFParityEliminationMatchingHardnessBarrier

/-! A nontransitive three-option component can admit a conservative match or obstruct it. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open Fundamental (chords)

set_option maxHeartbeats 5800000
set_option maxRecDepth 13000

theorem emitted_menus_three {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {r : Clause Nat} (used : r ∈ choices (Fundamental.prepare (emit f))) : r.length = 3 := by
  obtain ⟨d,inDemands,rfl⟩ := List.mem_map.mp used
  obtain ⟨e,inNeeded,rfl⟩ := List.mem_map.mp inDemands
  have inBoard := (List.mem_filter.mp inNeeded).1
  obtain ⟨c,inChords,rfl⟩ := List.mem_map.mp inBoard
  have same : (demand (Fundamental.row (greedyTree (supportEdges (emit f))) c)).filter
      (ChoiceLeaf.feasible (labelFrame (emit f))) =
      demand (Fundamental.row (greedyTree (supportEdges (emit f))) c) := by
    apply List.filter_eq_self.mpr
    intro l hl
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    exact every_option_feasible shape v
  change ((demand (Fundamental.row (greedyTree (supportEdges (emit f))) c)).filter
    (ChoiceLeaf.feasible (labelFrame (emit f)))).length = 3
  rw [same,demand,List.length_map]
  exact row_three (width_of_exact shape) inChords

private theorem pad_cap (v : Nat) : padding.vars.count v ≤ 3 := by
  by_cases bounded : v < 7
  · interval_cases v <;> decide +kernel
  · simp [padding,CNF.vars,
      show (0 : Nat) ≠ v by omega,show (1 : Nat) ≠ v by omega,show (2 : Nat) ≠ v by omega,
      show (3 : Nat) ≠ v by omega,show (4 : Nat) ≠ v by omega,show (5 : Nat) ≠ v by omega,
      show (6 : Nat) ≠ v by omega]

theorem pathControl_new_accepts :
    specialize (emit padding) = none ∧ componentProbe (emit padding) = some true := by
  have shape : padding.IsExactThreeDistinct :=
    padded_shape (f := ([] : CNF Nat)) (by simp [CNF.IsExactThreeDistinct])
  have width := width_of_exact shape
  have actual : guarded padding = emit padding := by decide +kernel
  have small := guarded_small_components width pad_cap
  rw [actual] at small
  refine ⟨?_,componentProbe_of_ternary_menus (emit_shape _) (emitted_ready width) small ?_⟩
  · have none := image_matching_stalls ([] : CNF Nat)
    exact none
  · intro i
    exact (emitted_menus_three shape (List.getElem_mem i.isLt)).ge

def unitsWithExit : CNF Nat := [[(0,true)],[(0,true)],[(0,false),(1,true)]]
def oppositeUnits : CNF Nat := [[(0,true)],[(0,false)],[(0,false),(1,true)]]

theorem width_controls : WidthThree unitsWithExit ∧ WidthThree oppositeUnits := by
  constructor <;> intro r used <;>
    simp only [unitsWithExit,oppositeUnits,List.mem_cons,List.not_mem_nil,or_false] at used <;>
    rcases used with rfl | rfl | rfl <;> decide

private theorem control_caps (v : Nat) :
    unitsWithExit.vars.count v ≤ 3 ∧ oppositeUnits.vars.count v ≤ 3 := by
  by_cases bounded : v < 2
  · interval_cases v <;> decide +kernel
  · simp [unitsWithExit,oppositeUnits,CNF.vars,
      show (0 : Nat) ≠ v by omega,show (1 : Nat) ≠ v by omega]

theorem pathControls_same_matching_instance :
    SmallComponents (guarded unitsWithExit) ∧ SmallComponents (guarded oppositeUnits) ∧
      componentLists (guarded unitsWithExit) = componentLists (guarded oppositeUnits) :=
  ⟨guarded_small_components width_controls.1 (fun v => (control_caps v).1),
    guarded_small_components width_controls.2 (fun v => (control_caps v).2),by decide +kernel⟩

theorem pathControl_matching_can_miss :
    componentProbe (guarded unitsWithExit) = none ∧ (∃ a,parityEval (guarded unitsWithExit) a = true) := by
  refine ⟨by decide +kernel, (guarded_sat width_controls.1).mpr ?_⟩
  exact ⟨fun _ => true,by decide +kernel⟩

theorem pathControl_matching_refusal_can_be_unsat :
    componentProbe (guarded oppositeUnits) = none ∧ ¬ (∃ a,parityEval (guarded oppositeUnits) a = true) := by
  refine ⟨by decide +kernel,fun yes => ?_⟩
  obtain ⟨a,fit⟩ := (guarded_sat width_controls.2).mp yes
  cases h : a 0 <;> simp [oppositeUnits,CNF.eval_cons,Clause.eval_cons,Literal.eval,h] at fit

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded
