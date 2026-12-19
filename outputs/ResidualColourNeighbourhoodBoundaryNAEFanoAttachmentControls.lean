import ResidualColourNeighbourhoodBoundaryNAEFanoAttachmentHardness

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FanoAttachments

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires

set_option maxRecDepth 22000
set_option maxHeartbeats 55000000

private def site : FanoBoundary.Site := ((0,1,2),(3,4,5,6))
private def exposed : Row := [(0,true),(1,true),(2,true)]
private def unsatCore : Formula := exposed :: FanoBoundary.body (site,[])
private def satCore : Formula := exposed :: FanoBoundary.body (site,[true])

theorem closed_core_controls :
    ParityClosure.solve unsatCore = some false ∧ ParityClosure.solve satCore = some true := by
  decide +kernel

private theorem unsat_width : unsatCore.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

private theorem sat_width : satCore.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

private theorem unsat_linear : LinearRows unsatCore := by
  unfold LinearRows
  decide +kernel

private theorem sat_linear : LinearRows satCore := by
  unfold LinearRows
  decide +kernel

theorem matched_stable_formulas :
    let no := JointFixed.padded unsatCore
    let yes := JointFixed.padded satCore
    Stable no ∧ Stable yes ∧
      no.map (List.map Prod.fst) = yes.map (List.map Prod.fst) ∧
      ¬ no.NAESatisfiable ∧ yes.NAESatisfiable := by
  refine ⟨padded_stable unsat_width unsat_linear,padded_stable sat_width sat_linear,by decide +kernel,?_,?_⟩
  · intro model
    have impossible := (ParityClosure.solve_exact closed_core_controls.1).mpr
      ((JointFixed.padded_sat _).mp model)
    contradiction
  · exact (JointFixed.padded_sat _).mpr ((ParityClosure.solve_exact closed_core_controls.2).mp rfl)

theorem matched_attachments_recover :
    JointFixed.checkedStrip (JointFixed.padded unsatCore) = some unsatCore ∧
    JointFixed.checkedStrip (JointFixed.padded satCore) = some satCore :=
  ⟨JointFixed.checked_strip_padded _,JointFixed.checked_strip_padded _⟩

#print axioms closed_core_controls
#print axioms matched_stable_formulas
#print axioms matched_attachments_recover

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FanoAttachments
