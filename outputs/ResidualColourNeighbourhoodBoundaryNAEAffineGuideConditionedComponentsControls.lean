import ResidualColourNeighbourhoodBoundaryNAEAffineGuideConditionedComponentsNative
import ResidualColourNeighbourhoodBoundaryNAEAffineGuideConditionedComponentsSwitches

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ConditionedComponents

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board BoardSat)
open PhaseJoin.AffineClauseLearning (pin)

set_option maxRecDepth 28500
set_option maxHeartbeats 46000000

theorem switch_family_accepts_at_fixed_depth (n : Nat) :
    preprocess 0 1 (Switches.family n) = true ∧ solve 0 1 (Switches.family n) = some true := by
  have yes := preprocess_of_common_port (Switches.family_short n) (Switches.family_common n)
    (Switches.family_chart_sat n false)
  exact ⟨yes,by simp [solve,yes]⟩

private def tailRow (i : Nat) (b : Bool) : Row :=
  [(Switches.left i b,true),(20 + 4*i + (if b then 2 else 0),true),(21 + 4*i + (if b then 2 else 0),true)]

private def linkedTails : Formula :=
  Switches.family 2 ++ (List.range 2).flatMap (fun i => [tailRow i false,tailRow i true])

private def state : Board := Propagation.init linkedTails
private def low : Board := condition state (0,false)
private def high : Board := condition state (0,true)

theorem hub_splits_surviving_rows :
    (ReducedComponents.components state).length = 1 ∧
    ReducedComponents.certified 1 state = false ∧
    assess 1 0 state = none ∧
    low.2.length = 4 ∧ high.2.length = 4 ∧
    (ReducedComponents.components low).length = 4 ∧ (ReducedComponents.components high).length = 4 ∧
    assess 1 0 low = some true ∧ assess 1 0 high = some true ∧
    assess 1 1 state = some true ∧ solve 1 1 linkedTails = some true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

private def denied : Board :=
  ([pin (Switches.left 0 false,false),pin (Switches.left 0 true,false)] ++ chart (Switches.family 1),
    Switches.family 1)

theorem both_sections_refute :
    XORSAT.solve denied.1 = true ∧ assess 0 0 denied = none ∧
    assess 0 0 (condition denied (0,false)) = some false ∧
    assess 0 0 (condition denied (0,true)) = some false ∧
    assess 0 1 denied = some false ∧ ¬ BoardSat denied := by
  have found : assess 0 1 denied = some false := by decide +kernel
  have incl : RankSearch.Charted denied := fun e h => List.mem_append_right _ h
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,found,?_⟩
  exact fun sat => Bool.false_ne_true ((assess_exact incl (Switches.family_short 1) found).mpr sat)

private def chartMiss : Formula := [[(0,true),(1,true),(2,true)],[(0,false),(1,true),(2,true)]]

theorem chart_failure_is_only_conditional :
    assess 0 1 (Propagation.init chartMiss) = some false ∧
    (∃ a : Nat → Bool, chartMiss.evalNAE a = true) ∧ solve 0 1 chartMiss ≠ some false := by
  have sat : chartMiss.NAESatisfiable := ⟨fun v => v == 1,by decide +kernel⟩
  exact ⟨by decide +kernel,sat,fun found => Bool.false_ne_true ((solve_exact found).mpr sat)⟩

private def repeated : Board := Propagation.init [[(0,true),(0,true),(7,true)]]

theorem repeated_occurrences_count :
    assess 0 0 (condition repeated (0,false)) = some false ∧
    assess 0 0 (condition repeated (0,true)) = some true := by
  exact ⟨by decide +kernel,by decide +kernel⟩

#eval ((ReducedComponents.components state).length,assess 1 0 state,
  (ReducedComponents.components low).length,(ReducedComponents.components high).length,
  assess 1 0 low,assess 1 0 high,assess 1 1 state,assess 0 1 denied,assess 0 1 (Propagation.init chartMiss))

#print axioms switch_family_accepts_at_fixed_depth
#print axioms hub_splits_surviving_rows
#print axioms both_sections_refute
#print axioms chart_failure_is_only_conditional
#print axioms repeated_occurrences_count

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ConditionedComponents
