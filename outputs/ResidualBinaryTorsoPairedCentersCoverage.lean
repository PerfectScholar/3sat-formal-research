import ResidualBinaryTorsoPairedCentersNative
import ResidualBinaryTorsoTwinCentersCoverage
import ResidualBinaryTorsoTwoCutGuardsCoverage

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.PairedCenters

open Cslib.Logic.PL

set_option maxHeartbeats 1200000 in
theorem paired_center_control :
    let q := reinforce TwinCenters.disconnected
    q.1.distinctVars.map (fun n => (Articulation.regions (q.1,n)).length) = [1,1,1,1] := rfl

end CanonicalResidual.BinaryTorsoPath.TwoCut.PairedCenters

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope.GuardControls

open Cslib.Logic.PL
open CanonicalResidual.BinaryTorsoPath

private theorem both_of_closed {f : CNF Nat} (h : TwoCut.Symmetric.closed f = true) : PureSweep.BothSigns f := by
  intro v hv b
  obtain ⟨r,hr,s,hs⟩ := CNF.mem_vars.mp hv
  have flipped := List.contains_iff_mem.mp (List.all_eq_true.mp h r hr)
  cases s <;> cases b
  · exact ⟨r,hr,hs⟩
  · exact ⟨_,flipped,List.mem_map_of_mem hs⟩
  · exact ⟨_,flipped,List.mem_map_of_mem hs⟩
  · exact ⟨r,hr,hs⟩

theorem pure_sweep_contrast (p : Located) :
    PureSweep.sweep (reinforcedGuard p true) = guarded p true ∧
      PureSweep.prepare (pairedGuardQuery p).1 = (pairedGuardQuery p).1 :=
  ⟨TwoCut.PairedCenters.positive_pure_sweep _ (both_of_closed (source_guard_closed p)),
    TwoCut.PairedCenters.pure_fixed _⟩

theorem rejecting_paired_centers (b : TwoCut.Bits) : ¬ TwoCut.admits (pairedGuardQuery rejectingBody) b := by
  rw [opposite_paired_center_profile]
  exact fun h => rejecting_control.2 ((different_guard_sat _).mpr h.2)

theorem accepting_paired_centers (b : TwoCut.Bits) :
    TwoCut.admits (pairedGuardQuery acceptingBody) b ↔ b.1 ≠ b.2 := by
  rw [opposite_paired_center_profile]
  exact ⟨And.left,fun h => ⟨h,(different_guard_sat _).mp accepting_control.2⟩⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope.GuardControls
