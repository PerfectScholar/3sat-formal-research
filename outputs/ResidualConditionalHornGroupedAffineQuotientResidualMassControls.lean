import ResidualConditionalHornGroupedAffineQuotientResidualMassFamily

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.ResidualMass.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts)

set_option maxRecDepth 35000
set_option maxHeartbeats 9500000

private theorem no_hub_in_cubes {names : List Nat} {r : Row} (inRow : r ∈ names.flatMap cube)
    (b : Bool) : (0,b) ∉ r := by
  intro used
  obtain ⟨j,_,source⟩ := List.mem_flatMap.mp inRow
  obtain ⟨k,zero⟩ := cube_name source used
  unfold wire at zero
  omega

theorem hub_restrict (names : List Nat) : (linked names).restrict 0 true = names.flatMap cube := by
  unfold linked CNF.restrict
  rw [List.filter_append]
  have keep : (names.flatMap cube).filter (fun r => decide ((0,true) ∉ r)) = names.flatMap cube :=
    List.filter_eq_self.mpr (fun _ used => decide_eq_true (no_hub_in_cubes used true))
  have reject : (names.map link).filter (fun r => decide ((0,true) ∉ r)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q used tested
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp used
    exact (of_decide_eq_true tested) (by simp [link])
  rw [keep,reject,List.append_nil]
  calc
    (names.flatMap cube).map (fun r => r.filter fun l => decide (l ≠ (0,!true))) =
        (names.flatMap cube).map id := by
      apply List.map_congr_left
      intro r used
      exact List.filter_eq_self.mpr (fun l hl => decide_eq_true
        (fun eq => no_hub_in_cubes used false (eq ▸ hl)))
    _ = _ := List.map_id _

theorem hub_fix_sat (names : List Nat) :
    ((linked names).restrict 0 true).Satisfiable ↔ (linked names).Satisfiable := by
  constructor
  · rintro ⟨a,localModel⟩
    exact ⟨Function.update a 0 true,(CNF.eval_restrict ..).symm.trans localModel⟩
  · rintro ⟨a,source⟩
    rw [hub_restrict]
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp source _
      (List.mem_append_left _ hr))⟩

def sample : Rows := linked [0,1,2]

theorem three_gates_control :
    (parts sample).length = 1 ∧ rank sample = 12 ∧ (splitRequests sample).length = 6 ∧
      ((splitRequests sample).map rank).sum = 48 := by decide +kernel

theorem pre_expansion_control :
    (parts (sample.restrict 0 true)).length = 3 ∧ (splitRequests (sample.restrict 0 true)).isEmpty = true := by
  decide +kernel

#print axioms hub_restrict
#print axioms hub_fix_sat
#print axioms three_gates_control
#print axioms pre_expansion_control

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.ResidualMass.Controls
