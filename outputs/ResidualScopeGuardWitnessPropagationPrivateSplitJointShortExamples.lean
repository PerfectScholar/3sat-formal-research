import ResidualScopeGuardWitnessPropagationPrivateSplitJointShortNative
import ResidualScopeGuardWitnessPropagationPrivateSplitJointExamples

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Short.Examples

open Cslib.Logic.PL
open CanonicalResidual.NAE (ThreeUniform LargeUnions)
open GuardAnchorChain (Fits)

def fourPins : Clause Nat := [(0,false),(1,false),(2,true),(3,true)]

theorem four_units_detect : solvePatch 1 ((Joint.Examples.fourSource,Joint.Examples.fourSource),fourPins) = false := by
  decide +kernel

def fiveSource : CNF Nat :=
  [[(0,true),(1,true),(5,true)],[(2,true),(3,true),(6,true)],[(4,false),(5,false),(6,false)]]

def fivePins : Clause Nat := [(0,false),(1,false),(2,false),(3,false),(4,true)]

def sixSource : CNF Nat :=
  [[(0,true),(1,true),(6,true)],[(2,true),(3,true),(7,true)],[(4,true),(5,true),(8,true)],[(6,false),(7,false),(8,false)]]

def sixPins : Clause Nat := [(0,false),(1,false),(2,false),(3,false),(4,false),(5,false)]

theorem five_shape : DistinctThree fiveSource ∧ Covers fiveSource (patch fiveSource) ∧
    ThreeUniform (patch fiveSource) ∧ LargeUnions (patch fiveSource) 3 ∧ (patch fiveSource).card = 3 := by
  refine ⟨by unfold DistinctThree; decide +kernel,by unfold Covers; decide +kernel,
    by unfold ThreeUniform; decide +kernel,?_,by decide +kernel⟩
  have checked : ∀ t ∈ (patch fiveSource).powerset, t.Nonempty → t.card ≤ 3 →
      2*t.card+1 ≤ (t.biUnion id).card := by decide +kernel
  exact fun t subset => checked t (Finset.mem_powerset.mpr subset)

theorem six_shape : DistinctThree sixSource ∧ Covers sixSource (patch sixSource) ∧
    ThreeUniform (patch sixSource) ∧ LargeUnions (patch sixSource) 4 ∧ (patch sixSource).card = 4 := by
  refine ⟨by unfold DistinctThree; decide +kernel,by unfold Covers; decide +kernel,
    by unfold ThreeUniform; decide +kernel,?_,by decide +kernel⟩
  have checked : ∀ t ∈ (patch sixSource).powerset, t.Nonempty → t.card ≤ 4 →
      2*t.card+1 ≤ (t.biUnion id).card := by decide +kernel
  exact fun t subset => checked t (Finset.mem_powerset.mpr subset)

theorem five_requires_binary : solvePatch 1 ((fiveSource,fiveSource),fivePins) = true ∧
    solvePatch 2 ((fiveSource,fiveSource),fivePins) = false ∧ ¬ ∃ a, Fits fivePins a ∧ fiveSource.eval a = true := by
  have results : solvePatch 1 ((fiveSource,fiveSource),fivePins) = true ∧
      solvePatch 2 ((fiveSource,fiveSource),fivePins) = false := by decide +kernel
  refine ⟨results.1,results.2,?_⟩
  intro existsModel
  obtain ⟨a,fit,model⟩ := existsModel
  have all : rowsOn fiveSource (patch fiveSource) = fiveSource := by decide +kernel
  have proof := solvePatch_exact (g := fiveSource) (f := fiveSource) (w := 2) (fun _ h => h) five_shape.1 five_shape.2.1
    five_shape.2.2.1 five_shape.2.2.2.1 five_shape.2.2.2.2.le (by decide) (by decide) fivePins (by decide +kernel)
  have yes := proof.mpr ⟨a,fit,all.symm ▸ model⟩
  simp [results.2] at yes

theorem six_binary_can_miss : solvePatch 2 ((sixSource,sixSource),sixPins) = true ∧
    ¬ ∃ a, Fits sixPins a ∧ sixSource.eval a = true := by
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨a,fit,model⟩
  have f0 : a 0 = false := (Literal.eval_eq_true_iff a (0,false)).mp (fit (0,false) (by decide +kernel))
  have f1 : a 1 = false := (Literal.eval_eq_true_iff a (1,false)).mp (fit (1,false) (by decide +kernel))
  have f2 : a 2 = false := (Literal.eval_eq_true_iff a (2,false)).mp (fit (2,false) (by decide +kernel))
  have f3 : a 3 = false := (Literal.eval_eq_true_iff a (3,false)).mp (fit (3,false) (by decide +kernel))
  have f4 : a 4 = false := (Literal.eval_eq_true_iff a (4,false)).mp (fit (4,false) (by decide +kernel))
  have f5 : a 5 = false := (Literal.eval_eq_true_iff a (5,false)).mp (fit (5,false) (by decide +kernel))
  have need : a 6 = true ∧ a 7 = true ∧ a 8 = true ∧ (a 6 = false ∨ a 7 = false ∨ a 8 = false) := by
    simpa [sixSource,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,f0,f1,f2,f3,f4,f5,or_assoc,and_assoc] using model
  simp [need.1,need.2.1,need.2.2.1] at need

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Short.Examples
