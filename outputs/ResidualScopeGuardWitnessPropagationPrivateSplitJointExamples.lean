import ResidualScopeGuardWitnessPropagationPrivateSplitJointCheck
import ResidualScopeGuardWitnessPropagationPrivateSplitExamples

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Examples

open Cslib.Logic.PL
open CanonicalResidual.NAE (Hypergraph ThreeUniform LargeUnions Agrees)

private abbrev eight := CNF.relabel visible PrivateSplit.Examples.allEight
private abbrev flip := CNF.relabel visible PrivateSplit.Examples.oneSignFlip

theorem one_support_groups_eight : (patch eight).card = 1 ∧ (gather (eight,eight.take 1)).length = 8 := by
  decide +kernel

theorem one_support_refutes : Learns 1 eight [[]] := by
  apply Learns.add Learns.init
  refine ⟨by decide,eight,fun _ used => used,one_support_groups_eight.1.le,?_⟩
  intro a _ fictitious
  exact (PrivateSplit.Examples.all_eight_unsat ⟨a ∘ visible,by simpa using fictitious⟩).elim

theorem one_sign_flip_blocks_refutation : ¬ Learns 1 flip [[]] := by
  intro trace
  have model : flip.eval (fun _ => false) = true := by decide +kernel
  have conflict := learns_sound trace model
  simp [CNF.eval_cons,Clause.eval_nil] at conflict

def fourSource : CNF Nat := [[(0,true),(1,true),(4,true)],[(2,false),(3,false),(4,false)]]
def fourScope : List Nat := [0,1,2,3]
def fourSample : TernaryTable.Sample := [2,3]

theorem four_input_shape : ThreeUniform (patch fourSource) ∧ LargeUnions (patch fourSource) 2 ∧
    Covers fourSource (patch fourSource) ∧ (patch fourSource).card = 2 := by
  constructor
  · unfold ThreeUniform
    decide +kernel
  constructor
  · have each : ∀ t ∈ (patch fourSource).powerset, t.Nonempty → t.card ≤ 2 →
        2*t.card+1 ≤ (t.biUnion id).card := by decide +kernel
    exact fun t subset => each t (Finset.mem_powerset.mpr subset)
  exact ⟨by unfold Covers; decide +kernel,by decide +kernel⟩

theorem four_pins_can_conflict : check ((fourSource,fourSource),fourScope,fourSample) = true ∧
    ¬ ∃ b, Agrees fourScope.toFinset (TernaryTable.assignment fourSample) b ∧ fourSource.eval b = true := by
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨b,agrees,model⟩
  have b0 : b 0 = false := agrees 0 (by decide +kernel)
  have b1 : b 1 = false := agrees 1 (by decide +kernel)
  have b2 : b 2 = true := agrees 2 (by decide +kernel)
  have b3 : b 3 = true := agrees 3 (by decide +kernel)
  cases pivot : b 4 <;> simp [fourSource,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,b0,b1,b2,b3,pivot] at model

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Examples
