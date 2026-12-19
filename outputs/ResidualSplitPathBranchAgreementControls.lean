import ResidualSplitPathBranchAgreement

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BranchAgreement.Controls

open Cslib.Logic.PL

private def twoWays : CNF Nat :=
  [[(1,false),(2,true),(3,true)],[(1,true),(2,true),(4,true)],
   [(1,true),(3,true),(4,true)],[(1,false),(5,true),(4,true)]]

private def seed := initial (SeedBoundary.setup twoWays) (1,true)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem shared_exclusion_uses_different_pairs :
    (branch (SeedBoundary.setup twoWays) seed (2,true)).isSome = true ∧
    (branch (SeedBoundary.setup twoWays) seed (3,true)).isSome = true ∧
    (share (SeedBoundary.setup twoWays) seed).contains (ban 4) = true ∧
    (share (SeedBoundary.setup twoWays) seed).contains (mark (5,true)) = true ∧
    (share (SeedBoundary.setup twoWays) seed).contains (mark (2,true)) = false ∧
    (share (SeedBoundary.setup twoWays) seed).contains (mark (3,true)) = false ∧
    (SeedFeedback.outside (SeedBoundary.setup twoWays)
      (SeedFeedback.close (SeedBoundary.setup twoWays) (1,true))).contains 4 = false := by
  decide +kernel

private def chooseBoth (enabled : Bool) : CNF Nat :=
  [[(1,false),(2,true)],[(1,true),(2,true),(3,true)],
   [(1,false),(4,true),(5,true)],[(1,false),(6,true),(7,true)],
   [(4,false),(1,true)],[(6,false),(1,true)],
   [(5,!enabled),(3,true)],[(7,!enabled),(3,true)],[(3,false),(1,true)]]

theorem width_conflict_eliminates_only_bad_choice :
    branch (SeedBoundary.setup (chooseBoth true))
      (initial (SeedBoundary.setup (chooseBoth true)) (1,true)) (5,true) = none ∧
    SeedAutarky.clash (SeedAutarky.trace (chooseBoth true) (5,true)) = false ∧
    passes (chooseBoth true) (component (SeedBoundary.setup (chooseBoth true)) (1,true)) = true := by
  decide +kernel

theorem consensus_strictly_extends_seed_feedback :
    SeedFeedback.erasedNames (chooseBoth true) = [] ∧
    erasedNames (chooseBoth true) = [1,2,4,6] ∧
    erase (chooseBoth true) = [[(5,false),(3,true)],[(7,false),(3,true)]] := by
  decide +kernel

theorem two_viable_choices_can_stall_at_same_seed :
    (chooseBoth true).map (List.map Prod.fst) = (chooseBoth false).map (List.map Prod.fst) ∧
    passes (chooseBoth false) [1,2,4,6] = true ∧
    (branch (SeedBoundary.setup (chooseBoth false))
      (initial (SeedBoundary.setup (chooseBoth false)) (1,true)) (5,true)).isSome = true ∧
    passes (chooseBoth false) (component (SeedBoundary.setup (chooseBoth false)) (1,true)) = false ∧
    erasedNames (chooseBoth false) = [2,3,4,5,6,7] := by
  decide +kernel

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BranchAgreement.Controls
