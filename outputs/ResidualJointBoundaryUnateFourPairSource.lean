import ResidualJointBoundaryUnateFourPairCompleteness
import ResidualJointBoundaryUnateFourPairScanNative

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open IncidenceSaturated.Relative.Rounds (sourceSweep source_sweep_poly source_sweep_sat source_sweep_width)

set_option maxHeartbeats 1450000
set_option maxRecDepth 15000

theorem prefer_poly : ComputableInPolyTime preferBatch encCNF (encOption encCNF) := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) (g : CNF Nat) => some g)
    PrivateSplits.reduce_poly reduce_poly ((optionSome encCNF).comp (snd encCNF encCNF))
  apply run.of_enc_eq
  intro f
  cases h : PrivateSplits.reduce f <;> simp [preferBatch,h]

def sourceStep (f : CNF Nat) : CNF Nat :=
  let g := sourceSweep f
  (preferBatch g).getD g

theorem source_step_three (f : CNF Nat) : sourceStep f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  have old := source_sweep_width f
  cases hit : preferBatch (sourceSweep f)
  · rw [sourceStep,hit,Option.getD_none]
    exact (and_iff_right old).trans (source_sweep_sat f)
  · rename_i g
    have width := prefer_width hit old
    rw [sourceStep,hit,Option.getD_some]
    exact (and_iff_right width).trans ((prefer_sat hit).trans (source_sweep_sat f))

attribute [local irreducible] preferBatch sourceSweep in
theorem source_step_poly : ComputableInPolyTime sourceStep encCNF encCNF := by
  unfold sourceStep
  have run := optionGetDWithInput prefer_poly (id' (encIn := encCNF))
  exact run.comp source_sweep_poly

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan
