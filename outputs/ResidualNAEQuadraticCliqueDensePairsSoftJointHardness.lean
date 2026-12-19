import ResidualNAEQuadraticCliqueDensePairsSoftHardness
import ResidualNAEQuadraticCliqueDensePairsSoftPorts

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible)
open Recover

set_option maxHeartbeats 2900000
attribute [local irreducible] ComputableInPolyTime

def jointFixed (q : Residual.Query) : Bool :=
  (Cubic.Closure.next q.1 q.2).isNone && paidUndecided q

def JointFixedFeasible : Set Residual.Query := {q | jointFixed q = true ∧ Feasible q.2}

theorem joint_fixed_poly : ComputableInPolyTime jointFixed Residual.encQuery encBool := by
  let next := bool_not.comp Cubic.Closure.next_poly.optionIsSome
  have eq {α : Type} (o : Option α) : (!o.isSome) = o.isNone := by cases o <;> rfl
  have first : ComputableInPolyTime (fun q : Residual.Query => (Cubic.Closure.next q.1 q.2).isNone)
      Residual.encQuery encBool :=
    next.of_enc_eq (fun q => congrArg encBool (eq (Cubic.Closure.next q.1 q.2)).symm)
  exact bool_and' first paid_undecided_poly

theorem pad_joint_fixed (e : Energy) (floor : AboveFloor e) (clauses : Nat) :
    jointFixed (clauses,pad e) = true := by
  simp [jointFixed,paidUndecided,joint_rewrite_refuses,paid_run_undecided e floor]

theorem joint_fixed_reduction :
    PolyTimeReducible encCNF Residual.encQuery NAEEUThreeSAT JointFixedFeasible := by
  let middle := (fst encUnary encEnergy).prod ((pad_poly.comp supported_poly).comp (snd encUnary encEnergy))
  refine ⟨fun f => ((Residual.source f).1,pad (supportedInput (Residual.source f).2)),
    middle.comp Residual.source_poly,?_⟩
  intro f
  obtain ⟨scope,correct⟩ := supported_input (Residual.source f).2
  change f ∈ NAEEUThreeSAT ↔ jointFixed ((Residual.source f).1,pad (supportedInput (Residual.source f).2)) = true ∧
    Feasible (pad (supportedInput (Residual.source f).2))
  rw [pad_joint_fixed _ scope,pad_exact,correct,Residual.source_exact]
  simp

theorem joint_fixed_npComplete : NPComplete Residual.encQuery JointFixedFeasible := by
  have guard : JointFixedFeasible ∈ NP Residual.encQuery :=
    mem_NP_of_guard joint_fixed_poly Residual.feasible_mem_NP (fun _ => Iff.rfl)
  exact ⟨guard,NAEEUThreeSAT_npHard.trans joint_fixed_reduction⟩

#print axioms joint_fixed_poly
#print axioms pad_joint_fixed
#print axioms joint_fixed_reduction
#print axioms joint_fixed_npComplete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock
