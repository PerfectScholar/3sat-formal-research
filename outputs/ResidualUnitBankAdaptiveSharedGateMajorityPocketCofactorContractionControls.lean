import ResidualUnitBankAdaptiveSharedGateMajorityPocketCofactorContraction
import ResidualUnitBankAdaptiveSharedGateMajorityPocketCofactorPromiseControls

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Contraction.Controls

open Cslib.Logic.PL Cslib.Complexity
open Promise (plant target)

set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

theorem original_negative_probe_misses : rejects (plant Promise.Controls.contradicted) target = false :=
  Promise.cofactor_query_misses PairEraseSemantic.emptyCube_width

theorem original_positive_probe_misses : rejects (plant Promise.Controls.oneFlip) target = false :=
  Promise.cofactor_query_misses Promise.Controls.oneFlip_shape

theorem negative_now_decided : answer (plant Promise.Controls.contradicted,target) = some false := by
  decide +kernel

theorem positive_now_decided : answer (plant Promise.Controls.oneFlip,target) = some true := by
  decide +kernel

def coupled : CNF Nat := [[(0,true),(9,true)],[(9,false),(1,true),(2,true)],[(9,false)]]

theorem third_occurrence_prevents_projection : catalog coupled = [] ∧ project coupled = coupled := by
  decide +kernel

theorem ungated_merge_is_unsound : Clause.eval (fun v : Nat => v == 1) [(0,true),(1,true),(2,true)] = true ∧
    ¬ ∃ b : Bool,coupled.eval (Function.update (fun v => v == 1) 9 b) = true := by
  decide +kernel

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Contraction.Controls
