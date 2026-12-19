import ResidualHornSharedProductFrontierNative
import ResidualHornSharedProductBranchReplayPath

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Frontier

open Cslib.Logic.PL Cslib.Complexity
open SharedJoinHardness (Frames)

set_option maxHeartbeats 2600000
set_option maxRecDepth 19000

private def twoPass : Frames := ([[(0,true),(1,true)]],[⟨[0],false⟩])

theorem two_pass_exposes_new_private_name :
    size twoPass = 3 ∧ size (step twoPass) = 1 ∧ size (step (step twoPass)) = 0 ∧
      solve twoPass = some true := by decide +kernel

private def conflict : Frames := ([[(0,true),(1,true)],[(1,false)]],[⟨[0],false⟩])

theorem induced_boundary_unit_preserves_conflict :
    size (reduce conflict) = 2 ∧ solve conflict = some false := by decide +kernel

theorem connected_paths_solved_before_lift (k : Nat) (enough : 2 ≤ k) :
    let p := BranchReplay.Barrier.frame (BranchReplay.Barrier.path (4*k))
    BranchReplay.solve p = none ∧ size (reduce p) = 0 ∧ solve p = some true := by
  let p := BranchReplay.Barrier.frame (BranchReplay.Barrier.path (4*k))
  have apart : ∀ v ∈ p.1.vars,v ∉ XORSAT.labels p.2 := by
    intro v _ used
    obtain ⟨_,none,_⟩ := XORSAT.mem_labels.mp used
    exact List.not_mem_nil none
  obtain ⟨sat,old⟩ := BranchReplay.Barrier.connected_paths_still_decline k enough
  obtain ⟨b,solved⟩ := solve_disjoint (BranchReplay.Barrier.frame_thin _) apart
  have bTrue : b = true := (solve_exact solved).mpr sat
  exact ⟨old,reduce_zero_of_disjoint apart,bTrue ▸ solved⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Frontier
