import ResidualPrivateLinkCoreSingleScanBarrier
import ReplayEmptyAffineBinary1590

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.SingleScan.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.LinearPivotUnitBinary.Controls
open CanonicalResidual.PrivateLinkComponents.Projection
open CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core

theorem strict_pass_control :
    target ∉ close (fixture false) ∧ target ∈ EmptyAffine.close (fixture false) := by
  refine ⟨?_,EmptyAffine.Controls.original_learns_target⟩
  rw [SingleScan.close_eq (fixtures_linear false)]
  intro learned
  have yes := (SilentPivot.tautology_iff_eval target).mp (List.mem_filter.mp learned).2 (fun _ => false)
  simp [target,Clause.eval_cons,Literal.eval] at yes

theorem one_clause_unresolved :
    Saturation.run (sourceImage [[(1,true),(2,true),(3,true)]]) = none := by
  apply source_sat_unresolved
  exact ⟨(EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel),⟨fun _ => true,by decide +kernel⟩⟩

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.SingleScan.Controls
