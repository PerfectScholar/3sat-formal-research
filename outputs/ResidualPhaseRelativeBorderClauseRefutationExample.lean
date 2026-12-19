import ResidualPhaseRelativeBorderClauseRefutationRun
import ResidualPhaseRelativeBorderForcedCycle

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.ClauseRefutation

open Cslib.Logic.PL Cslib.Complexity

def guardedRow : Clause Nat := [(3,true),(4,true),(5,true)]

/-! The positive and negative halves of an odd cycle have different guards. -/
def splitCycle : CNF Nat := [guardedRow,
  [(3,true),(0,true),(1,true)], [(4,true),(0,false),(1,false)],
  [(3,true),(1,true),(2,true)], [(4,true),(1,false),(2,false)],
  [(3,true),(2,true),(0,true)], [(4,true),(2,false),(0,false)]]

theorem splitCycle_ternary : ∀ r∈splitCycle, r.length=3 := by decide

theorem splitCycle_no_single_pins : ForcedBatch.forced splitCycle=[] := by decide

theorem splitCycle_no_local_witness : Learn.Ready splitCycle := by
  unfold Learn.Ready
  decide

theorem splitCycle_no_binary : HornHull.binaryPart splitCycle=[] := rfl

theorem splitCycle_refutes_pair : refutes splitCycle [(3,false),(4,false)]=true := by
  let binary : CNF Nat := [(5,true)]::ForcedBatch.OddCycle.cycle
  have projected : HornHull.binaryPart (splitCycle.restrictList [(3,false),(4,false)]) = binary := rfl
  have no : TwoSAT.solve binary=false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨_,a,model⟩ := (TwoSAT.solve_eq_true_iff_mem _).mp yes
    exact ForcedBatch.OddCycle.cycle_unsat ⟨a,(Bool.and_eq_true_iff.mp model).2⟩
  rw [refutes,projected,no]
  rfl

theorem splitCycle_shortens : shorten splitCycle guardedRow=[(3,true),(4,true)] := by
  have denied : canDrop splitCycle guardedRow (5,true)=true := accepts_refutation splitCycle_refutes_pair
  have no3 : canDrop splitCycle guardedRow (3,true)=false := by decide
  have no4 : canDrop splitCycle guardedRow (4,true)=false := by decide
  unfold guardedRow at no3 no4 denied ⊢
  simp only [shorten,List.find?_cons,no3,no4,denied]
  rfl

theorem splitCycle_strict : Minimum.bits (sweep splitCycle)<Minimum.bits splitCycle := by
  exact sweep_strict (show guardedRow∈splitCycle from List.mem_cons_self)
    (show (5,true)∈guardedRow by decide) (accepts_refutation splitCycle_refutes_pair)

theorem splitCycle_previous_passes_fixed :
    ForcedBatch.restrict splitCycle=splitCycle ∧ Learn.step splitCycle=splitCycle := by
  refine ⟨by simp [ForcedBatch.restrict,splitCycle_no_single_pins],?_⟩
  exact (Learn.step_fixed_iff _).mpr ⟨splitCycle_no_local_witness,by decide⟩

theorem splitCycle_step_decreases : Minimum.bits (step splitCycle)<Minimum.bits splitCycle :=
  (ForcedBatch.step_bits _).trans_lt splitCycle_strict

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem splitCycle_encodings :
    Minimum.bits splitCycle=497 ∧ Minimum.bits (sweep splitCycle)=463 := by decide

end CanonicalResidual.ProjectionWidth.RelativeBorder.ClauseRefutation
