import ResidualScopeGuardWitnessPropagationPrivateSplitJointSixArms
import ResidualScopeGuardWitnessPropagationPrivateSplitJointShortExamples

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Six.Examples

open Cslib.Logic.PL
open GuardAnchorChain (Fits)
open NAE (ThreeUniform LargeUnions)

theorem six_detected : Six.solvePatch ((Short.Examples.sixSource,Short.Examples.sixSource),Short.Examples.sixPins) = false := by
  decide +kernel

def alternatePins : Clause Nat := [(0,true),(1,false),(2,false),(3,false),(4,false),(5,false)]
def alternateModel (v : Nat) : Bool := v == 0 || v == 7 || v == 8

theorem six_one_phase_relaxed : Six.solvePatch ((Short.Examples.sixSource,Short.Examples.sixSource),alternatePins) = true ∧
    Fits alternatePins alternateModel ∧ Short.Examples.sixSource.eval alternateModel = true := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  unfold Fits
  decide +kernel

theorem cached_arms_distinguish_phases :
    let src := Short.Examples.sixSource
    let arms := armCatalog (src,[0,1,2,3,4,5])
    arms.length = 3 ∧ noStarFromCatalog (src,arms,[]) = false ∧ noStarFromCatalog (src,arms,[0]) = true := by
  decide +kernel

def sevenSource : CNF Nat :=
  [[(0,true),(7,true),(10,true)],[(1,true),(2,true),(8,true)],[(3,true),(4,true),(9,true)],
   [(5,false),(6,false),(10,false)],[(7,false),(8,false),(9,false)]]

def sevenPins : Clause Nat := [(0,false),(1,false),(2,false),(3,false),(4,false),(5,true),(6,true)]

theorem seven_shape : DistinctThree sevenSource ∧ Covers sevenSource (patch sevenSource) ∧
    ThreeUniform (patch sevenSource) ∧ LargeUnions (patch sevenSource) 5 ∧ (patch sevenSource).card = 5 := by
  refine ⟨by unfold DistinctThree; decide +kernel,by unfold Covers; decide +kernel,
    by unfold ThreeUniform; decide +kernel,?_,by decide +kernel⟩
  have checked : ∀ t ∈ (patch sevenSource).powerset, t.Nonempty → t.card ≤ 5 →
      2*t.card+1 ≤ (t.biUnion id).card := by decide +kernel
  exact fun t subset => checked t (Finset.mem_powerset.mpr subset)

theorem seven_indirect_unit_missed : Six.solvePatch ((sevenSource,sevenSource),sevenPins) = true ∧
    ¬ ∃ a, Fits sevenPins a ∧ sevenSource.eval a = true := by
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨a,fit,model⟩
  have bit (l : Literal Nat) (used : l ∈ sevenPins) : a l.1 = l.2 := (Literal.eval_eq_true_iff ..).mp (fit l used)
  have b0 : a 0 = false := bit (0,false) (by decide +kernel)
  have b1 : a 1 = false := bit (1,false) (by decide +kernel)
  have b2 : a 2 = false := bit (2,false) (by decide +kernel)
  have b3 : a 3 = false := bit (3,false) (by decide +kernel)
  have b4 : a 4 = false := bit (4,false) (by decide +kernel)
  have b5 : a 5 = true := bit (5,true) (by decide +kernel)
  have b6 : a 6 = true := bit (6,true) (by decide +kernel)
  have constraints : (a 7 = true ∨ a 10 = true) ∧ a 8 = true ∧ a 9 = true ∧ a 10 = false ∧
      (a 7 = false ∨ a 8 = false ∨ a 9 = false) := by
    simpa [sevenSource,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,b0,b1,b2,b3,b4,b5,b6,or_assoc,and_assoc] using model
  obtain ⟨link,eight,nine,localOff,center⟩ := constraints
  have seven : a 7 = true := by simpa [localOff] using link
  simp [seven,eight,nine] at center

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Six.Examples
