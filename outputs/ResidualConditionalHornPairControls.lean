import ResidualConditionalHornPairDecision
import ResidualSameScopeClosedHornControls

namespace CanonicalResidual.ConditionalHornPairs.Controls

open Cslib.Logic.PL Cslib.Complexity
open BinaryHeadBundles (order)

set_option maxRecDepth 24500
set_option maxHeartbeats 7200000

def switch : Rows :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,false),(2,true)],
    [(0,false),(1,true),(2,false)],[(0,false),(1,false),(2,false)]]

def endpointCore : Rows :=
  [[(0,true),(1,true)],[(0,true),(1,false)],[(0,false),(1,true)],[(0,false),(1,false)]]

theorem switch_needs_separate_masks :
    2 ∉ endpointCore.vars ∧ TwoSAT.solve endpointCore = false ∧
    endpointCore.all (unpinned (pack (recorded switch))).contains = true ∧
    (proposed (pack (recorded switch))).contains 2 = true ∧
    TwoSAT.solve (branch (pack (recorded switch)) 2 false) = true ∧
    TwoSAT.solve (branch (pack (recorded switch)) 2 true) = true ∧
    TwoSAT.solve (branch (pack (recorded switch)) 2 false ++ branch (pack (recorded switch)) 2 true) = false := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def singleHost : Rows := [[(0,true),(1,true),(2,true)]]
def otherHost : Rows := [[(1,true),(0,true),(3,true)]]
def pair : BinaryHeadBundles.Head := order (0,true) (1,true)

theorem all_parents_must_vanish :
    (pack (recorded singleHost)).contains (pair,some (2,true)) = true ∧
    (pack (recorded (singleHost ++ otherHost))).contains (pair,none) = true ∧
    (branch (pack (recorded singleHost)) 2 true).contains (BinaryHeadBundles.clause pair) = false ∧
    (branch (pack (recorded (singleHost ++ otherHost))) 2 true).contains (BinaryHeadBundles.clause pair) = true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private abbrev previous := SameScopeTrim.BinaryClosure.ClosedHorn.Controls.variant

theorem resolves_previous_variant :
    SameScopeTrim.BinaryClosure.ClosedHorn.run previous = none ∧ run previous = some true :=
  ⟨SameScopeTrim.BinaryClosure.ClosedHorn.Controls.changing_one_sign_blocks_the_common_renaming.2,
    by decide +kernel⟩

theorem phase_recovery_of_previous_variant :
    SameScopeTrim.BinaryClosure.ClosedHorn.phaseRecover (PinnedBalancedPadding.Phases.painted previous) = none ∧
    phaseRecover (PinnedBalancedPadding.Phases.painted previous) = some [] :=
  ⟨SameScopeTrim.BinaryClosure.ClosedHorn.Controls.same_result_on_private_mode_boards.2,by decide +kernel⟩

#print axioms switch_needs_separate_masks
#print axioms all_parents_must_vanish
#print axioms resolves_previous_variant
#print axioms phase_recovery_of_previous_variant

end CanonicalResidual.ConditionalHornPairs.Controls
