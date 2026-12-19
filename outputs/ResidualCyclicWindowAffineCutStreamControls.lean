import ResidualCyclicWindowAffineCutStreamSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.CutStream.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 2400000
set_option maxRecDepth 15500

def same (x y : Nat) : CNF Nat := [[(x,true),(y,false)],[(x,false),(y,true)]]

def left : CNF Nat := same 0 1 ++ [[(0,false)]]

def right (bad : Bool) : CNF Nat := same 6 7 ++ [[(7,bad)]]

def ties : Rows := [⟨[1,2],false⟩,⟨[3,4],false⟩,⟨[5,6],false⟩]

def chain (scramble bad : Bool) : State :=
  (ties,if scramble then left ++ same 4 5 ++ same 2 3 ++ right bad
    else left ++ same 2 3 ++ same 4 5 ++ right bad)

def ranks (s : State) : List Nat :=
  let gs := Marginal.layout s
  (List.range (gs.length + 1)).map fun i => (cutRows s.1 (gs.take i).flatten).length

theorem global_three (bad : Bool) : (Marginal.interfaceRows (chain false bad)).length = 3 := by
  cases bad <;> decide +kernel

theorem natural_ranks (bad : Bool) : ranks (chain false bad) = [0,1,1,1,0] := by
  cases bad <;> decide +kernel

theorem scrambled_ranks (bad : Bool) : ranks (chain true bad) = [0,1,3,1,0] := by
  cases bad <;> decide +kernel

theorem reordered (bad : Bool) (a : Nat → Bool) :
    (chain false bad).2.eval a = (chain true bad).2.eval a := by
  have perm : (chain false bad).2.Perm (chain true bad).2 := by cases bad <;> decide +kernel
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff,perm.mem_iff]

theorem chain_sat : Satisfiable (chain false false) := by
  refine ⟨fun _ => false,?_,by decide⟩
  intro e he
  simp only [chain,Bool.false_eq_true,ite_false,ties,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

theorem chain_unsat : ¬ Satisfiable (chain false true) := by
  rintro ⟨a,affine,body⟩
  have binaryEq (x y : Nat) (hr : same x y ⊆ (chain false true).2) : a x = a y := by
    have one := (CNF.eval_eq_true_iff ..).mp body [(x,true),(y,false)] (hr (by simp [same]))
    have other := (CNF.eval_eq_true_iff ..).mp body [(x,false),(y,true)] (hr (by simp [same]))
    cases xx : a x <;> cases yy : a y <;> simp [Clause.eval_cons,Literal.eval,xx,yy] at one other ⊢
  have affineEq {x y : Nat} (used : (⟨[x,y],false⟩ : AffineRows.Eqn) ∈ ties) :
      a x = a y := by
    have rule : a x + (a y + 0) = false := affine _ used
    cases xx : a x <;> cases yy : a y <;> simp_all
  have l₀ : a 0 = false := by
    have q := (CNF.eval_eq_true_iff ..).mp body [(0,false)] (by simp [chain,left,same])
    simpa [Clause.eval_cons,Literal.eval] using q
  have r₁ : a 7 = true := by
    have q := (CNF.eval_eq_true_iff ..).mp body [(7,true)] (by simp [chain,right,same])
    simpa [Clause.eval_cons,Literal.eval] using q
  have h01 := binaryEq 0 1 (fun _ h => List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ h))))
  have h23 := binaryEq 2 3 (fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  have h45 := binaryEq 4 5 (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))
  have h67 := binaryEq 6 7 (fun _ h => List.mem_append_right _ (List.mem_append_left _ h))
  have h12 := affineEq (x := 1) (y := 2) (by simp [ties])
  have h34 := affineEq (x := 3) (y := 4) (by simp [ties])
  have h56 := affineEq (x := 5) (y := 6) (by simp [ties])
  exact Bool.false_ne_true (l₀.symm.trans (h01.trans (h12.trans (h23.trans
    (h34.trans (h45.trans (h56.trans (h67.trans r₁))))))))

#print axioms global_three
#print axioms natural_ranks
#print axioms scrambled_ranks
#print axioms reordered
#print axioms chain_sat
#print axioms chain_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.CutStream.Controls
