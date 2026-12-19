import ResidualPrivateLinkCoreHardness
import ResidualAffineEmptyThreeEncoding

namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.TwoTerminal.ThreeBoundaryNeutral (table)

set_option maxHeartbeats 2300000
set_option maxRecDepth 23500

private def satisfiableSource : CNF Nat := [[(1,true),(2,true),(3,true)]]

theorem accepts_source_residual : (toResidual satisfiableSource).val.Satisfiable := by
  apply (toResidual_correct satisfiableSource).mpr
  refine ⟨(EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel),?_⟩
  exact ⟨fun _ => true,by decide +kernel⟩

theorem rejects_source_residual : ¬ (toResidual AffineEmptyThreeEncoding.unsatTriple).val.Satisfiable :=
  fun yes => AffineEmptyThreeEncoding.unsatTriple_unsat ((toResidual_correct _).mp yes).2

theorem table_replay :
    table.length = 12 ∧
    (CompanionCollapse.collapse table).length = 12 ∧
    links (CompanionCollapse.collapse table) = [] ∧
    (Saturation.prepare table).length = 12 ∧
    OrientedLinkBatch.Reduction.binary (Saturation.prepare table) = false := by
  decide +kernel

theorem table_ready : Ready table := by
  refine ⟨TwoTerminal.ThreeBoundaryNeutral.table_linear,by decide +kernel,?_⟩
  intro v used b
  obtain ⟨r,hr,c,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  have bound : v < 9 := TwoTerminal.ThreeBoundaryNeutral.range hr hl
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp TwoTerminal.ThreeBoundaryNeutral.balanced v (List.mem_range.mpr bound))
  cases b
  · exact le_of_eq (beq_iff_eq.mp left).symm
  · exact le_of_eq (beq_iff_eq.mp right).symm

theorem table_route : Saturation.run table =
    PinSummary.ExteriorScope.SharedBinaryProbeClosure.AffineFeedback.run table :=
  run_reaches_affine table_ready (by decide +kernel)

#eval
  let g := CompanionCollapse.collapse table
  let r := Saturation.prepare table
  (table.length,g.length,(links g).length,r.length,OrientedLinkBatch.Reduction.binary r)

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Controls
