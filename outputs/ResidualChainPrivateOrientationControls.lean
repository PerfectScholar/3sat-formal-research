
import ResidualChainPrivateOrientationWires
import ResidualLowDegreeSchedule

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation.Image.Controls

open Cslib.Logic.PL Cslib.Complexity

private def blocked : CNF Nat := [[(0,true)],[(0,false)]]
private def repaired : CNF Nat := [[(0,true)],[(0,true)]]

theorem matched_rows :
    (normalized (reduce blocked)).map List.length = (normalized (reduce repaired)).map List.length ∧
    (normalized (reduce blocked)).length = 12 ∧ (normalized (reduce repaired)).length = 12 ∧
    (preSpread blocked).length = 4 ∧ (preSpread repaired).length = 4 := by
  rw [hard_image_width_trace,hard_image_width_trace,hard_row_count,hard_row_count]
  decide +kernel

theorem opposite_cores :
    ¬ (preSpread blocked).Satisfiable ∧ (preSpread repaired).Satisfiable := by
  rw [preSpread_exact,preSpread_exact]
  constructor
  · intro bad
    have sat : blocked.Satisfiable := bad.2
    obtain ⟨a,satisfies⟩ := sat
    cases h : a 0 <;> simp [blocked,CNF.eval_cons,Clause.eval_cons,Literal.eval,h] at satisfies
  · have sat : repaired.Satisfiable := ⟨fun _ => true,by decide +kernel⟩
    exact ⟨by decide,sat⟩

private def oneTriple : CNF Nat := [[(0,true),(1,false),(2,true)]]

theorem single_wires_have_degree_three :
    let f := ConflictTransversal.ClassRelaxation.SeparateRows.spread oneTriple
    (SingletonScope.neighbors f (ConflictTransversal.ClassRelaxation.SeparateRows.wire 0 0)).length = 3 ∧
    (SingletonScope.neighbors f (ConflictTransversal.ClassRelaxation.SeparateRows.wire 0 1)).length = 3 := by
  decide +kernel

#print axioms single_wires_have_degree_three
#print axioms matched_rows
#print axioms opposite_cores

end CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation.Image.Controls
