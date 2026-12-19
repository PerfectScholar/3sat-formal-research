import ResidualPinnedBalancedPaddingPhaseBounds

namespace CanonicalResidual.PinnedBalancedPadding.Phases.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 3600000

def combined : Rows :=
  [[(0,true)],[(0,false),(1,false)],[(0,false),(17,true)],[(1,true),(17,true)],
    [(2,false),(3,false)],[(1,false),(2,false)]]

def slotPaid (m : Nat → Bool) (l : Lit) : Bool := !homeName l.1 && (m (l.1 % 16) == l.2)

theorem no_uniform_slot_assignment (m : Nat → Bool) :
    combined.all (fun r => homeRow r || r.any (slotPaid m)) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro all
  have left := List.all_eq_true.mp all [(0,false),(1,false)] (by decide)
  have right := List.all_eq_true.mp all [(0,false),(17,true)] (by decide)
  cases h : m 1 <;> simp [homeRow,homeName,slotPaid,h] at left right

theorem merged_phase_rows (p : Nat → Bool) :
    (board combined).eval p = ( (!p 0) && p 1) := by
  change CNF.eval p [[(0,false)],[(1,true)],[(0,true),(1,true)],[(0,false)]] = _
  cases h : p 0 <;> cases k : p 1 <;> simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h,k]

theorem different_blocks_recover :
    PinnedBalancedPadding.recover combined = none ∧ thin (board combined) = true ∧
    recover combined = some [[(0,true)]] := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

def incompatibleModes : Rows := [[(1,true)],[(2,false)]]

theorem private_model_can_escape_both_modes :
    incompatibleModes.Satisfiable ∧ thin (board incompatibleModes) = true ∧
    recover incompatibleModes = none := by
  exact ⟨⟨fun v => v == 1,by decide +kernel⟩,by decide +kernel,by decide +kernel⟩

theorem three_private_blocks_need_a_ternary_row :
    thin (board [[(1,true),(17,false),(33,true)]]) = false := by
  decide +kernel

#print axioms no_uniform_slot_assignment
#print axioms merged_phase_rows
#print axioms different_blocks_recover
#print axioms private_model_can_escape_both_modes
#print axioms three_private_blocks_need_a_ternary_row

end CanonicalResidual.PinnedBalancedPadding.Phases.Controls
