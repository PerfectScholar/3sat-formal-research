import ResidualLinearPacketForestSelection
import CslibFrontier.Algorithms.Lean.Query.Matroid.Intersection

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.ForestSelect

open Cslib.Query

def oracle : {ι : Type} → IndepPairQuery Pick ι → ι :=
  IndepPairQuery.pair (IndepQuery.oracleOf graphicCheck) (IndepQuery.oracleOf partitionCheck)

theorem best_as_query (ms : Menus) : (matroidIntersection (Batch.catalogue ms)).eval oracle = best ms := by
  rw [eval_matroidIntersection]
  rfl

theorem matcher_query_bound :
    UpperBound (matroidIntersection (α := Pick)) List.length (fun n => 2*n*(n+1)^2) :=
  matroidIntersection_upperBound

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.ForestSelect
