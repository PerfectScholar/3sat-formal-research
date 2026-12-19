import ResidualMonotoneSelectorAffineInterfaceNative
import ResidualMonotoneSelectorAffineInterfaceScope

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface

open Cslib.Logic.PL

set_option maxRecDepth 9000
set_option maxHeartbeats 1700000

private def phasePlan : Plan :=
  ([],([((0,1),[(10,true)]),((2,3),[(11,true)])],[[(0,1)]]))

private def freeBridge : Closed :=
  ([⟨[10,11,12],false⟩,⟨[13],false⟩], [[(12,false)]])

private def fixedBridge : Closed :=
  ([⟨[10,11,12],false⟩,⟨[11],false⟩], [[(12,false)]])

theorem free_affine_variable_releases_the_clause :
    hiddenLabels freeBridge.1 (visible phasePlan freeBridge) = [11,13] ∧
      (observe phasePlan freeBridge).1 = [] ∧
      reachable freeBridge (deltaSeeds phasePlan) = [10,11,12] ∧
      reachable (observe phasePlan freeBridge) (deltaSeeds phasePlan) = [10] ∧
      (splitCore phasePlan (observe phasePlan freeBridge)).2.2 = [[(12,false)]] := by
  decide +kernel

theorem constrained_affine_variable_leaves_a_visible_link :
    hiddenLabels fixedBridge.1 (visible phasePlan fixedBridge) = [11] ∧
      (observe phasePlan fixedBridge).1 = [⟨[10,12],false⟩] ∧
      reachable (observe phasePlan fixedBridge) (deltaSeeds phasePlan) = [10,12] ∧
      (splitCore phasePlan (observe phasePlan fixedBridge)).1.2 = [[(12,false)]] := by
  decide +kernel

theorem ignoring_delta_names_drops_a_real_equation :
    (trim fixedBridge fixedBridge.2.vars).1 = [] ∧
      (observe phasePlan fixedBridge).1 = [⟨[10,12],false⟩] := by
  decide +kernel

theorem zero_variable_contradiction_survives :
    (observe phasePlan ([⟨[11],false⟩,⟨[11],true⟩],[])).1 = [⟨[],true⟩] := by
  decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface
