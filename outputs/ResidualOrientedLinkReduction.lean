import ResidualOrientedLinkBatchNative
import ResidualCompanionCollapseNative
import ResidualSharedAffineBinaryProbeNative

namespace CanonicalResidual.OrientedLinkBatch.Reduction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure

set_option maxHeartbeats 840000
set_option maxRecDepth 20000

def prepare (f : CNF Nat) : CNF Nat :=
  CompanionCollapse.collapse (CompanionCollapse.collapse (reduce (CompanionCollapse.collapse f)))

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  simp only [prepare,CompanionCollapse.collapse_sat,reduce_sat]

theorem prepare_length (f : CNF Nat) :
    (prepare f).length + (selected (CompanionCollapse.collapse f)).length ≤ f.length := by
  have first := CompanionCollapse.collapse_length f
  have link := reduce_length (CompanionCollapse.collapse f)
  have after := CompanionCollapse.collapse_length (reduce (CompanionCollapse.collapse f))
  have last := CompanionCollapse.collapse_length (CompanionCollapse.collapse (reduce (CompanionCollapse.collapse f)))
  change (CompanionCollapse.collapse (CompanionCollapse.collapse (reduce (CompanionCollapse.collapse f)))).length +
    (selected (CompanionCollapse.collapse f)).length ≤ f.length
  omega

def binary (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 2)

def run (f : CNF Nat) : Option Bool :=
  let g := prepare f
  if binary g then some (TwoSAT.solve g) else AffineFeedback.run f

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  change (if binary (prepare f) then some (TwoSAT.solve (prepare f)) else AffineFeedback.run f) = some b at hit
  split at hit
  · rename_i yes
    obtain rfl := (Option.some.inj hit).symm
    have thin : ∀ r ∈ prepare f,r.length ≤ 2 := fun r used =>
      of_decide_eq_true (List.all_eq_true.mp yes r used)
    exact ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right thin)).trans (prepare_sat f)
  · exact AffineFeedback.run_exact hit

theorem prepare_poly : ComputableInPolyTime prepare encCNF encCNF :=
  CompanionCollapse.collapse_poly.comp (CompanionCollapse.collapse_poly.comp (reduce_poly.comp CompanionCollapse.collapse_poly))

theorem run_poly : ComputableInPolyTime run encCNF (encOption encBool) := by
  let check : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => decide (p.2.length ≤ 2))
      (encPair encCNF BatchBinary.encRow) encBool :=
    (unary_le' (length_list BatchBinary.encLit) (const 2)).comp (snd encCNF BatchBinary.encRow)
  have narrow : ComputableInPolyTime binary encCNF encBool := by
    unfold binary
    exact allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 2))
      (id' (encIn := encCNF)) check
  exact (narrow.comp prepare_poly).ite
    ((optionSome encBool).comp (TwoSAT.computableInPolyTime_solve.comp prepare_poly)) AffineFeedback.run_poly

end CanonicalResidual.OrientedLinkBatch.Reduction
