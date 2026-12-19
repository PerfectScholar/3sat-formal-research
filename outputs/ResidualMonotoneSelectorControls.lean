import ResidualMonotoneSelectorNative
import ResidualMonotoneSelectorSperner

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone

open Cslib.Logic.PL

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

private def gates : List Gated :=
  [((0,1),((30,31),(10,true),(11,false),(12,true))),
    ((2,3),((32,33),(13,false),(14,true),(15,true)))]

private def umbrella : Terms :=
  [[0,1,4],[0,1,2,3],[0,1,5],[2,3,6],[0,1,7],[2,3,8]]

theorem merged_before_emitting_rows :
    valid (umbrella,gates) = true ∧ (candidates umbrella []).length = 6 ∧
      (observed umbrella gates []).length = 3 ∧ (basis umbrella gates []).length = 2 ∧
        (jobs ((umbrella,gates),[])).length = 2 := by
  decide +kernel

theorem incomparable_terms_give_dominated_footprints :
    ¬ (([0,1,4] : List Nat) ⊆ [0,1,2,3]) ∧ ¬ (([0,1,2,3] : List Nat) ⊆ [0,1,4]) ∧
      inside [(0,1)] [(0,1),(2,3)] = true ∧ strict [(0,1)] [(0,1),(2,3)] = true ∧
      [(0,1),(2,3)] ∈ observed umbrella gates [] ∧ [(0,1),(2,3)] ∉ basis umbrella gates [] := by
  decide +kernel

theorem head_pin_removes_gate_from_comparison :
    keys gates [(32,true)] = [(0,1)] ∧ basis umbrella gates [(32,true)] = [[]] ∧
      jobs ((umbrella,gates),[(32,true)]) =
        [[[(32,true)],[(13,false),(14,true),(15,true)]]] := by
  decide +kernel

private def gatesFour : List Gated := (List.range 4).map fun i =>
  ((2*i,2*i+1),((40+2*i,41+2*i),(10+3*i,true),(11+3*i,true),(12+3*i,false)))

private def pairsOfGateTerms : Terms :=
  [[0,1,2,3],[0,1,4,5],[0,1,6,7],[2,3,4,5],[2,3,6,7],[4,5,6,7]]

theorem four_gates_attain_sperner_bound :
    valid (pairsOfGateTerms,gatesFour) = true ∧
      (keys gatesFour []).length = 4 ∧
      (basis pairsOfGateTerms gatesFour []).length = 6 ∧
      (jobs ((pairsOfGateTerms,gatesFour),[])).length = Nat.choose 4 2 := by
  decide +kernel

private def bad : List Gated := [((0,1),((4,31),(10,true),(11,false),(12,true)))]

theorem hidden_selector_refused :
    valid (umbrella,bad) = false ∧ run ((umbrella,bad),[]) = none := by
  decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone
