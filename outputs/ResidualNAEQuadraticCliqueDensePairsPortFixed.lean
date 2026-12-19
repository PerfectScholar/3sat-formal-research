import ResidualNAEQuadraticCliqueDensePairsPortPair
import ResidualNAEQuadraticCliqueDensePairsPortAssembly
import ResidualNAEQuadraticCliqueDensePairsHardness

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible)
open Recover

set_option maxHeartbeats 5500000
attribute [local irreducible] ComputableInPolyTime

theorem PortObstruction.joint_rewrite_refuses {e : Energy} (shape : PortObstruction e.2)
    (cubic : Cubic.next e = none) (clauses : Nat) : Cubic.Closure.next clauses e = none := by
  simp [Cubic.Closure.next,cubic,FiveBoundary.Closure.next,FourBoundary.Closure.next,
    BoundaryClosure.next,shape.pair_next_refuses,shape.triple_next_refuses,
    shape.four_next_refuses,shape.five_next_refuses]

theorem joint_rewrite_refuses (e : Energy) (clauses : Nat) :
    Cubic.Closure.next clauses (pad e) = none :=
  (pad_port_obstruction e).joint_rewrite_refuses (cubic_refuses e) clauses

def rewriteFixedCheck (q : Residual.Query) : Bool :=
  directCheck q.2 && (Cubic.Closure.next q.1 q.2).isNone

def RewriteFixedFeasible : Set Residual.Query := {q | rewriteFixedCheck q = true ∧ Feasible q.2}

private abbrev Q := Residual.encQuery
private abbrev E := encEnergy
private abbrev B := encBool

theorem rewrite_fixed_check_poly : ComputableInPolyTime rewriteFixedCheck Q B := by
  let direct := direct_check_poly.comp (snd encUnary E)
  let none := bool_not.comp Cubic.Closure.next_poly.optionIsSome
  have check := bool_and' direct none
  have same {α : Type} (o : Option α) : (!o.isSome) = o.isNone := by cases o <;> rfl
  exact check.of_enc_eq (fun q => by simp only [rewriteFixedCheck,Function.comp_apply,same])

theorem padded_rewrite_fixed (e : Energy) (clauses : Nat) :
    rewriteFixedCheck (clauses,pad e) = true := by
  simp [rewriteFixedCheck,pad_passes,joint_rewrite_refuses]

theorem rewrite_fixed_reduction : PolyTimeReducible encCNF Q NAEEUThreeSAT RewriteFixedFeasible := by
  let middle := (fst encUnary E).prod (pad_poly.comp (snd encUnary E))
  refine ⟨fun f => ((Residual.source f).1,pad (Residual.source f).2),middle.comp Residual.source_poly,fun f => ?_⟩
  change f ∈ NAEEUThreeSAT ↔
    rewriteFixedCheck ((Residual.source f).1,pad (Residual.source f).2) = true ∧ Feasible (pad (Residual.source f).2)
  rw [padded_rewrite_fixed,pad_exact,Residual.source_exact]
  simp

theorem rewrite_fixed_npComplete : NPComplete Q RewriteFixedFeasible := by
  let send : Residual.Query → Residual.Query := fun q => if rewriteFixedCheck q then q else (0,(-1,[]))
  have time : ComputableInPolyTime send Q Q :=
    rewrite_fixed_check_poly.ite (id' (encIn := Q)) (const (0,(-1,[])))
  have back : PolyTimeReducible Q Q RewriteFixedFeasible {q | Feasible q.2} := by
    refine ⟨send,time,fun q => ?_⟩
    by_cases h : rewriteFixedCheck q = true
    · simp [RewriteFixedFeasible,send,h]
    · have no : ¬ Feasible (-1,[]) := by
        rintro ⟨a,impossible⟩
        norm_num [energyCost] at impossible
      simp [RewriteFixedFeasible,send,h,no]
  exact ⟨back.mem_NP Residual.feasible_mem_NP,NAEEUThreeSAT_npHard.trans rewrite_fixed_reduction⟩

theorem rewrite_fixed_mem_P_iff : RewriteFixedFeasible ∈ P Q ↔ ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc := by
  constructor
  · intro h α enc
    exact rewrite_fixed_npComplete.P_eq_NP_of_mem_P h enc
  · intro equal
    rw [equal Q]
    exact rewrite_fixed_npComplete.1

#print axioms PortObstruction.joint_rewrite_refuses
#print axioms joint_rewrite_refuses
#print axioms rewrite_fixed_check_poly
#print axioms padded_rewrite_fixed
#print axioms rewrite_fixed_reduction
#print axioms rewrite_fixed_npComplete
#print axioms rewrite_fixed_mem_P_iff

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs
