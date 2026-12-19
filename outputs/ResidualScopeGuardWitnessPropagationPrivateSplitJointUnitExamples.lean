import ResidualScopeGuardWitnessPropagationPrivateSplitJointUnitNative
import ResidualScopeGuardWitnessPropagationPrivateSplitJointGroupsExamples
import ResidualNAESparseExistence

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Unit.Examples

open Cslib.Logic.PL
open NAE (Hypergraph ThreeUniform LargeUnions Coloring)

set_option maxHeartbeats 1600000

theorem seven_by_propagation : [] ∈ residual (Six.Examples.sevenSource,Six.Examples.sevenPins) ∧
    solve (Six.Examples.sevenSource,Six.Examples.sevenPins) = some false := by
  decide +kernel

theorem ten_by_propagation : [] ∈ residual (Groups.Examples.tenSource,Groups.Examples.tenPins) ∧
    solve (Groups.Examples.tenSource,Groups.Examples.tenPins) = some false := by
  decide +kernel

def alteredPins : Clause Nat := (0,false) :: Groups.Examples.tenPins.tail

theorem ten_one_pin_flipped : solve (Groups.Examples.tenSource,alteredPins) = some true := by
  decide +kernel

theorem ten_without_pins_peels : residual (Groups.Examples.tenSource,[]) = Groups.Examples.tenSource ∧
    Groups.Examples.tenSource ≠ [] ∧ Peel.core Groups.Examples.tenSource = [] ∧
    solve (Groups.Examples.tenSource,[]) = some true := by
  decide +kernel

private theorem fixed_when_no_units {f : CNF Nat} (none : f.findUnit? = none) : f.unitPropagate = f := by
  unfold CNF.unitPropagate CNF.unitPropagateWithTrail
  cases f.length <;> simp [CNF.unitPropagateWithTrailAux,none]

theorem uncolorable_uniform_declines {es : Hypergraph} (size : ThreeUniform es)
    (uncolorable : ¬ ∃ a, Coloring es a) : solve (NAE.encode es,[]) = none := by
  let f := NAE.encode es
  have width : ∀ r ∈ f, r.length = 3 := fun r hr => (NAE.uniform_encode es size r hr).1
  have none : f.findUnit? = none := CNF.findUnit?_eq_none_iff.mpr fun r hr => by rw [width r hr]; decide
  have fixed : residual (f,[]) = f := fixed_when_no_units none
  have noEmpty : [] ∉ f := by
    intro h
    have eq := width [] h
    simp at eq
  by_cases checked : f.all Peel.rowCheck && (Peel.core f).isEmpty
  · have positive : solve (f,[]) = some true := by simp only [solve,fixed,finish,ite_eq_right noEmpty,checked,ite_true]
    obtain ⟨a,_,model⟩ := (solve_exact positive).mp rfl
    exact (uncolorable ⟨a,NAE.eval_encode.mp model⟩).elim
  · simp only [solve,show residual (NAE.encode es,[]) = f from fixed,finish,ite_eq_right noEmpty,ite_eq_right checked]

theorem fixed_cap_incomplete (cap : Nat) :
    ∃ es : Hypergraph, ThreeUniform es ∧ LargeUnions es cap ∧ (¬ ∃ a, Coloring es a) ∧ solve (NAE.encode es,[]) = none := by
  obtain ⟨es,size,expanded,no⟩ := NAE.SparseConstruction.exists_expanding_uncolorable cap
  exact ⟨es,size,expanded,no,uncolorable_uniform_declines size no⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Unit.Examples
