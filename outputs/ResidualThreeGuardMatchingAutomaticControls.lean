import ResidualThreeGuardMatchingSchedule
import ResidualThreeGuardMatchingControls

namespace CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic.Controls

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardMiddleCut

set_option maxHeartbeats 760000

def retained : Clause Nat := [(40,true),(41,false)]

def raw (changed : Bool) : CNF Nat :=
  (Distributed.formula (GuardedMatchings.Controls.network changed)) ++ [retained]

def border : List Nat := [0,1,2]

theorem same_supports : (raw false).map (List.map Prod.fst) = (raw true).map (List.map Prod.fst) := rfl

theorem right_cut_batched (changed : Bool) :
    (sweep (raw changed,border)).length = (if changed then 4 else 5) ∧
    retained ∈ sweep (raw changed,border) := by
  cases changed <;> decide +kernel

theorem find_from_raw (changed : Bool) :
    ∃ g, find (raw changed) = some g ∧ g.length < (raw changed).length := by
  have listed : border ⊆ (raw changed).distinctVars := by
    have scan : border.all ((raw changed).distinctVars.contains) = true := by
      cases changed <;> decide +kernel
    exact fun v used => List.contains_iff_mem.mp (List.all_eq_true.mp scan v used)
  have order : border.Pairwise (· < ·) := by decide +kernel
  have someDrop : (sweep (raw changed,border)).length < (raw changed).length := by
    have sourceCount : (raw changed).length = 15 := by cases changed <;> rfl
    rw [(right_cut_batched changed).1,sourceCount]
    cases changed <;> decide
  cases h : find (raw changed) with
  | none =>
    have same := (find_none_iff (raw changed)).mp h border (by decide +kernel) order listed
    exact (Nat.ne_of_lt someDrop same).elim
  | some g =>
    exact ⟨g,rfl,(find_spec h).choose_spec.2.2⟩

private theorem raw_unsat : ¬ (raw false).Satisfiable := by
  rintro ⟨a,yes⟩
  apply GuardedMatchings.Controls.signs_control_global_result.1
  rw [raw,CNF.eval_append,Bool.and_eq_true] at yes
  exact ⟨a,yes.1⟩

private theorem raw_sat : (raw true).Satisfiable := by
  obtain ⟨a,yes⟩ := GuardedMatchings.Controls.signs_control_global_result.2
  let g := Distributed.formula (GuardedMatchings.Controls.network true)
  have fresh : 40 ∉ g.vars := by
    change 40 ∉ (Distributed.formula (GuardedMatchings.Controls.network true)).vars
    decide +kernel
  let b := Function.update a 40 true
  have same : g.eval b = g.eval a := by
    apply CNF.eval_congr
    intro v used
    by_cases hv : v = 40
    · subst v
      exact (fresh used).elim
    · exact Function.update_of_ne hv true a
  have plus : Clause.eval b retained = true := by simp [retained,b,Clause.eval_cons,Literal.eval]
  have model : g.eval a = true := yes
  refine ⟨b,?_⟩
  change (g ++ [retained]).eval b = true
  rw [CNF.eval_append,same,model]
  simp [CNF.eval_cons,plus]

theorem opposite_after_saturation :
    ¬ (closure (raw false)).Satisfiable ∧ (closure (raw true)).Satisfiable :=
  ⟨fun h => raw_unsat ((closure_sat _).mp h),(closure_sat _).mpr raw_sat⟩

end CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic.Controls
