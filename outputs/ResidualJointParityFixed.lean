import ResidualJointParityBinary
import ResidualAffineClauseLearningNative

/-! Condition a mixed query and solve all jointly coupled affine rows once the ordinary clauses are units. -/
namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.JointParity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem encNames)
open AffineClauseLearning (pin pin_poly)
open TernaryTable (Sample assignment)

def unitEquation (c : Clause Nat) : Eqn := if c.isEmpty then ⟨[],true⟩ else pin (c.headD (0,false))

theorem unit_exact {c : Clause Nat} (small : c.length ≤ 1) (a : Assignment) :
    (unitEquation c).Holds a ↔ c.eval a = true := by
  rcases c with _ | ⟨x,_ | ⟨y,ys⟩⟩
  · simp [unitEquation,AffineEquation.Holds,Clause.eval_nil,Bool.zero_eq_false]
  · simp [unitEquation,AffineClauseLearning.pin_exact,Clause.eval_cons]
  · simp only [List.length_cons] at small
    omega

def fits (r : Residual) : Bool := r.2.all fun c => decide (c.length ≤ 1)

def board (r : Residual) : Equations := r.2.map unitEquation ++ r.1

theorem board_exact {r : Residual} (fit : fits r = true) (a : Assignment) :
    (board r).Holds a ↔ r.1.Holds a ∧ r.2.eval a = true := by
  have units (c : Clause Nat) (hc : c ∈ r.2) := unit_exact (decide_eq_true_eq.mp (List.all_eq_true.mp fit c hc)) a
  simp only [board,AffineSystem.Holds,List.forall_mem_append,List.forall_mem_map,CNF.eval_eq_true_iff]
  exact ⟨fun ⟨cs,f⟩ => ⟨f,fun c hc => (units c hc).mp (cs c hc)⟩,
    fun ⟨f,cs⟩ => ⟨fun c hc => (units c hc).mpr (cs c hc),f⟩⟩

def solve (r : Residual) : Option Bool := if fits r then some (XORSAT.solve (board r)) else none

theorem solve_exact {r : Residual} {b : Bool} (found : solve r = some b) : b = true ↔ residualSAT r := by
  unfold solve at found
  split at found
  · rename_i hit
    rw [← Option.some.inj found,XORSAT.solve_eq_true_iff]
    exact exists_congr (board_exact hit)
  · cases found

def evaluate (p : Query × Sample) : Option Bool := solve (conditionInput p)

theorem evaluate_exact {q : Query} {xs : Sample} {b : Bool} (found : evaluate (q,xs) = some b) :
    b = project (original q) q.2 (assignment xs) :=
  Bool.eq_iff_iff.mpr ((solve_exact found).trans (conditionInput_exact q xs))

theorem evaluate_complete {q : Query} (shape : ∀ c ∈ q.1.2, (HornBlock.localClause q.2 c).length ≤ 1) (xs : Sample) :
    evaluate (q,xs) = some (project (original q) q.2 (assignment xs)) := by
  have fit : fits (conditionInput (q,xs)) = true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨original,ho,rfl⟩ := List.mem_map.mp hc
    exact decide_eq_true_eq.mpr (shape original (List.mem_filter.mp ho).1)
  have e : evaluate (q,xs) = some (XORSAT.solve (board (conditionInput (q,xs)))) := by simp [evaluate,solve,fit]
  rw [e,evaluate_exact e]

private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit

private theorem unit_poly : ComputableInPolyTime unitEquation encRow encEqn := by
  have empty : ComputableInPolyTime (List.isEmpty : Clause Nat → Bool) encRow encBool := by fun_prop
  have head := headD (encA := encLit) (encL := encRow) (0,false)
  exact empty.ite (const (⟨[],true⟩ : Eqn)) (pin_poly.comp head)

theorem solve_poly : ComputableInPolyTime solve encResidual (encOption encBool) := by
  let f := snd encSystem encCNF
  have check := allWithInput (test := fun (_ : Residual) c => decide (c.length ≤ 1)) f
    (unary_le' ((length_list encLit).comp (snd encResidual encRow)) (const 1))
  have rows := listAppend' ((map unit_poly).comp f) (fst encSystem encCNF)
  exact check.ite ((optionSome encBool).comp (XORSAT.computableInPolyTime_solve.comp rows)) (const none)

theorem evaluate_poly : ComputableInPolyTime evaluate encPoint (encOption encBool) := solve_poly.comp conditionInput_poly

def evaluateCNF (p : HornBlock.Query × Sample) : Option Bool := evaluate (JointParityBinary.detach (extract p.1),p.2)

theorem evaluateCNF_exact {q : HornBlock.Query} {xs : Sample} {b : Bool} (found : evaluateCNF (q,xs) = some b) :
    b = project q.1.eval q.2 (assignment xs) := by
  have same : original (JointParityBinary.detach (extract q)) = q.1.eval :=
    funext fun a => (JointParityBinary.detach_exact (extract q) a).trans (extract_exact q a)
  simpa only [same,show (JointParityBinary.detach (extract q)).2 = q.2 from rfl] using evaluate_exact found

theorem evaluateCNF_poly : ComputableInPolyTime evaluateCNF HornBlock.encPoint (encOption encBool) :=
  evaluate_poly.comp ((JointParityBinary.detach_poly.comp (extract_poly.comp (fst HornBlock.encQuery encNames))).prod
    (snd HornBlock.encQuery encNames))

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.JointParity

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.JointParity.evaluate_complete
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.JointParity.evaluateCNF_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.JointParity.evaluateCNF_poly
