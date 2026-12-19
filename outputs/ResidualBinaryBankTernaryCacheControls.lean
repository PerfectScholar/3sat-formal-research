import ResidualBinaryBankTernaryCacheNative
import ResidualBinaryBankLearnedFrameControls

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryPairs.Controls

open Cslib.Logic.PL
open CanonicalResidual.BinaryBankHull.LearnedFrame.Controls (fixture fixture_shape)

set_option maxHeartbeats 950000
set_option maxRecDepth 12500

private def guard : Clause Nat := [(2,true),(3,true)]

theorem cached_guards :
    guard ∈ exterior (catalogue (fixture false).1) (0,1) ∧
    guard ∉ exterior (catalogue (fixture true).1) (0,1) := by
  decide +kernel

theorem pivot_witness_required :
    (5,guard) ∈ catalogue (fixture false).1 ∧ PairProjection.touches (0,5) guard = false ∧
    guard ∉ exterior (catalogue (fixture false).1) (0,5) ∧
    (PairProjection.outsideRows ((fixture false).1,(0,5))).eval (fun _ => false) = true ∧
      guard.eval (fun _ => false) = false := by
  decide +kernel

theorem cached_answers :
    decideWith (catalogue (fixture false).1) (fixture false) = some true ∧
    decideWith (catalogue (fixture true).1) (fixture true) = none := by
  rw [decideWith_same (fixture_shape false),decideWith_same (fixture_shape true)]
  exact ⟨CanonicalResidual.BinaryBankHull.LearnedFrame.Controls.opposite_decides,
    CanonicalResidual.BinaryBankHull.LearnedFrame.Controls.same_sign_declines⟩

theorem shared_scan_finds : scanWith (fixture false).1 (catalogue (fixture false).1) = some true := by
  rw [scanWith_same (fixture_shape false)]
  exact CanonicalResidual.BinaryBankHull.LearnedFrame.Controls.opposite_scan

end CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryPairs.Controls
