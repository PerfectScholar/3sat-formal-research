import ResidualColourNeighbourhoodBoundaryNAECoupledAutarkyInference
import ResidualColourNeighbourhoodBoundaryNAECappedCutControls
import ResidualColourNeighbourhoodBoundaryNAEPrefixPairChoicesFixed

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.CoupledAutarky

open Cslib.Logic.PL Cslib.Complexity CappedCut
open PrefixAutarky.PairChoices (Choice template)

set_option maxRecDepth 22700
set_option maxHeartbeats 13500000

private def fanoRows : Formula := NAE.fanoTriples.map (List.map (·,true))

theorem sat_control :
    (coupled 5 8 []).length = 30 ∧
      pairReduce (coupled 5 8 []) = coupled 5 8 [] ∧
      inferredReduce (coupled 5 8 []) = [] ∧ (coupled 5 8 []).NAESatisfiable := by
  refine ⟨rfl,pair_stuck (by decide) rfl,by decide +kernel,?_⟩
  exact (coupled_sat ..).mpr ⟨fun _ => false,rfl⟩

theorem unsat_control :
    (coupled 5 8 fanoRows).length = 58 ∧
      pairReduce (coupled 5 8 fanoRows) = coupled 5 8 fanoRows ∧
      inferredReduce (coupled 5 8 fanoRows) = shifted 5 8 fanoRows ∧
      ¬ (coupled 5 8 fanoRows).NAESatisfiable := by
  refine ⟨rfl,pair_stuck (by decide) (by decide),by decide +kernel,?_⟩
  have old : ¬ (pad 5 8 fanoRows).NAESatisfiable := fano_padding_control.2.2.1
  exact fun sat => old ((pad_sat ..).mpr ((coupled_sat ..).mp sat))

/-- A previous fixed-position obstruction is linear in its pair overlaps. The new
    proposal is empty on it, even though the exact closure accepts a supplied guide. -/
theorem prefix_control :
    (∀ choice : Choice, PrefixAutarky.mask (PrefixAutarky.PairChoices.orient choice template) = []) ∧
    propose template = [] ∧ inferredReduce template = template ∧ GuidedAutarky.reduce template [1,2,3] = [] := by
  exact ⟨PrefixAutarky.PairChoices.template_mask_empty,by decide +kernel,by decide +kernel,by decide +kernel⟩

#eval ((coupled 5 8 []).length,(inferredReduce (coupled 5 8 [])).length,
  (coupled 5 8 fanoRows).length,(inferredReduce (coupled 5 8 fanoRows)).length)

#print axioms sat_control
#print axioms unsat_control
#print axioms prefix_control

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.CoupledAutarky
