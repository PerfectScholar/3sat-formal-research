import ResidualCyclicWindowAffineMarginalInterface

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Marginal.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def repeatNames (order : List Nat) : Eqn := ⟨order.flatMap fun n => [n,n],false⟩

def ties : Rows :=
  [⟨[0,6],false⟩,⟨[1,6],false⟩,⟨[2,6],false⟩,
    ⟨[3,7],false⟩,⟨[4,7],false⟩,⟨[5,7],false⟩]

def matched (rightLast odd : Bool) : State :=
  let order := if rightLast then [0,1,2,3,4,5,6,7] else [6,7,0,1,2,3,4,5]
  (repeatNames order :: ties,
    [[(0,true),(1,false)],[(0,true),(2,false)],[(3,true),(4,false)],[(3,true),(5,false)],
      [(0,false),(3,true)],[(0,true),(3,false)],[(6,false),(7,!odd)],[(6,true),(7,odd)]])

theorem repeat_valid (order : List Nat) (a : Nat → Bool) : (repeatNames order).Holds a := by
  induction order with
  | nil => rfl
  | cons v rest ih =>
    change a v + (a v + ((rest.flatMap fun n => [n,n]).map a).sum) = false
    change ((rest.flatMap fun n => [n,n]).map a).sum = false at ih
    rw [ih]
    cases a v <;> rfl

theorem reorder_models (odd : Bool) (a : Nat → Bool) :
    ((matched true odd).1.Holds a ∧ (matched true odd).2.eval a = true) ↔
      ((matched false odd).1.Holds a ∧ (matched false odd).2.eval a = true) := by
  simp only [matched,AffineSystem.Holds,List.forall_mem_cons,repeat_valid,true_and]

theorem even_sat : Satisfiable (matched true false) := by
  refine ⟨fun _ => false,?_,by decide⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | h
  · exact repeat_valid _ _
  · simp only [ties,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem odd_unsat : ¬ Satisfiable (matched true true) := by
  rintro ⟨a,affine,body⟩
  have equal {u v : Nat} (eq : a u + (a v + 0) = false) : a u = a v := by
    cases hu : a u <;> cases hv : a v <;> simp_all
  have left := equal (u := 0) (v := 6) (affine ⟨[0,6],false⟩ (by simp [matched,ties]))
  have right := equal (u := 3) (v := 7) (affine ⟨[3,7],false⟩ (by simp [matched,ties]))
  have clause (r : Clause Nat) (hr : r ∈ (matched true true).2) : r.eval a = true :=
    (CNF.eval_eq_true_iff ..).mp body r hr
  have l₁ := clause [(0,false),(3,true)] (by simp [matched])
  have l₂ := clause [(0,true),(3,false)] (by simp [matched])
  have r₁ := clause [(6,false),(7,false)] (by simp [matched])
  have r₂ := clause [(6,true),(7,true)] (by simp [matched])
  cases h6 : a 6 <;> cases h7 : a 7 <;>
    simp [Clause.eval_cons,Literal.eval,left,right,h6,h7] at l₁ l₂ r₁ r₂

theorem old_pairs_stay_connected (odd : Bool) :
    let q := Pair.sparse (matched true odd)
    ∀ es ∈ Pair.candidates (rowOrder q.1), (Joint.groups (Pair.strip q es)).length = 1 := by
  let q := Pair.sparse (matched true odd)
  have check : (Pair.candidates (rowOrder q.1)).all
      (fun es => decide ((Joint.groups (Pair.strip q es)).length = 1)) = true := by
    cases odd <;> decide +kernel
  exact fun es he => of_decide_eq_true (List.all_eq_true.mp check es he)

theorem exact_two (rightLast odd : Bool) : (interfaceRows (matched rightLast odd)).length = 2 := by
  cases rightLast <;> cases odd <;> decide +kernel

def threeDirections : State :=
  ([⟨[0,3],false⟩,⟨[1,4],false⟩,⟨[2,5],false⟩],
    [[(0,true),(1,true)],[(0,true),(2,true)],[(3,true),(4,true)],[(3,true),(5,true)]])

theorem exact_three : (interfaceRows threeDirections).length = 3 := by decide +kernel

theorem three_minimum {loc cross : Rows}
    (partition : ∀ e ∈ loc, ∃ g ∈ layout threeDirections, e.vars ⊆ g)
    (same : ∀ a, ((cross ++ loc) : Rows).Holds a ↔ threeDirections.1.Holds a) :
    3 ≤ cross.length := by
  have live : XORSAT.Satisfiable threeDirections.1 := by
    refine ⟨fun _ => false,?_⟩
    intro e he
    simp only [threeDirections,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  rw [← exact_three]
  exact interface_minimal threeDirections live partition same

#print axioms reorder_models
#print axioms even_sat
#print axioms odd_unsat
#print axioms old_pairs_stay_connected
#print axioms exact_two
#print axioms exact_three
#print axioms three_minimum

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Marginal.Controls
