import BoxV2Irregular
import ResidualChoiceBipartite

namespace CanonicalResidual.Coverage.BoxV2Irregular.BipartiteAudit

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth.ChoiceBipartite
open CanonicalResidual.NAE.SharedSelectors (cutInstance)

def foundLabels : List Nat := [0,3,6,10,13,16,19]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem finds_model : ProjectionWidth.ChoiceBipartite.solve formula = some foundLabels := by
  decide +kernel

theorem finds_full_cut :
    ∃ ys : List Nat, solveCut formula = some ys ∧
      NAE.GlobalCut.score (fun l => l.eval (ys.contains ·))
        (cutInstance formula).1 = (cutInstance formula).2 := by
  have out : solveCut formula = some (liftWitness formula foundLabels) := by
    simp only [solveCut,finds_model,Option.map_some]
  exact ⟨_,out,solveCut_full_score out⟩

end CanonicalResidual.Coverage.BoxV2Irregular.BipartiteAudit

#print axioms CanonicalResidual.Coverage.BoxV2Irregular.BipartiteAudit.finds_model
#print axioms CanonicalResidual.Coverage.BoxV2Irregular.BipartiteAudit.finds_full_cut
