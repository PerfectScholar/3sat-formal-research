import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceSolver
import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisControls
import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisRecipeBarrier

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open Borrowed.Controls (ban localFrame localPlans localLeft localRight)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Controls (gate proxy)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Controls (candidateState candidate_unsatisfiable controlDemands)

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

def alternate : Clause Nat := [(16,true),(17,true)]

def fullDemands : CNF Nat := controlDemands ++ [alternate]

def expanded : CNF Nat := candidateState.2 ++ (localFrame ++
  [ban 16 0,ban 16 4,ban 16 5,ban 17 4,ban 17 5,ban 17 6,ban 17 7,
    ban 16 6,ban 16 2,ban 16 17])

def closedState : State :=
  (candidateState.1 ++ [Signed.equation alternate],expanded)

theorem closed_unsatisfiable : ¬ Satisfiable closedState := by
  rintro ⟨a,affine,body⟩
  have onlyOld : candidateState.1.Holds a := fun e used =>
    affine _ (List.mem_append_left _ used)
  have ordinary : candidateState.2.eval a = true :=
    (Bool.and_eq_true_iff.mp (by simpa only [closedState,expanded,CNF.eval_append] using body)).1
  exact candidate_unsatisfiable ⟨a,onlyOld,ordinary⟩

theorem known_witness_dominates :
    let p := Cached.prepare RecipeBarrier.view [proxy,alternate,target Reachable.Controls.pair.1,
      target Reachable.Controls.pair.2]
    let q := RecipeBarrier.leftRepair false false
    let r := RecipeBarrier.leftRepair true false
    let peer := probes p (menu p (RecipeBarrier.rightRepair false))
    dominates p peer q r = true := by
  decide +kernel

def hostRight : Clause Nat := [(18,true),(19,true)]

def switchFrame : CNF Nat :=
  [ban 1 4,ban 6 19,ban 7 18,ban 7 19,ban 16 18,ban 17 18,ban 17 19,ban 18 19,
    ban 6 7,ban 16 17] ++
    ([6,7,16,17].flatMap fun h => [ban h 4,ban h 5]) ++
    ([18,19].flatMap fun h => [ban h 1,ban h 2])

def switchPosition : Cached.Position :=
  Cached.prepare (GuardImplicationTable.build switchFrame,gate)
    [proxy,alternate,hostRight,localLeft,localRight]

def useProxy : Plan := ((localLeft,(0,true)),(((6,true),(1,true)),((7,true),(2,true))))

def useAlternate : Plan := ((localLeft,(0,true)),(((16,true),(1,true)),((17,true),(2,true))))

def early : Plan := ((localRight,(3,true)),(((18,true),(4,true)),((19,true),(5,true))))

def late : Plan := ((localRight,(3,true)),(((18,true),(5,true)),((19,true),(4,true))))

def switchPeers : List Probe := probes switchPosition [early,late]

theorem incomparable_recipes :
    dominates switchPosition switchPeers useProxy useAlternate = false ∧
    dominates switchPosition switchPeers useAlternate useProxy = false := by decide +kernel

theorem different_recipes_needed :
    Reachable.together switchPosition.1 useProxy early = false ∧
    Reachable.together switchPosition.1 useAlternate early = true ∧
    Reachable.together switchPosition.1 useProxy late = true ∧
    Reachable.together switchPosition.1 useAlternate late = false := by decide +kernel

#print axioms closed_unsatisfiable
#print axioms known_witness_dominates
#print axioms incomparable_recipes
#print axioms different_recipes_needed

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.Controls
