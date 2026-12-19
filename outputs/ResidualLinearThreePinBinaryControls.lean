import ResidualLinearThreePinBinaryLift
import ResidualLinearTwoPinRingControls

namespace CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.ThreePin.Controls

open Cslib.Logic.PL
open DistinctSupports (support)

set_option maxHeartbeats 650000

/-- A properly three-coloured K4. Only the sign of variable 1 in the last row changes. -/
def edges (changed : Bool) : List Edge :=
  [(0,(0,false),(1,true)),(0,(2,true),(3,true)),
   (1,(0,false),(2,true)),(1,(1,true),(3,true)),
   (2,(0,true),(3,false)),(2,(1,changed),(2,false))]

private def properCheck (es : List Edge) : Bool :=
  (es.all fun e => decide (e.1 < 3 ∧ e.2.1.1 ≠ e.2.2.1)) &&
    es.all fun e => es.all fun d => decide
      (e = d ∨ (ends e ∩ ends d).card ≤ 1 ∧ (e.1 = d.1 → Disjoint (ends e) (ends d)))

theorem paired_proper (changed : Bool) : Proper (edges changed) := by
  have scan : properCheck (edges changed) = true := by cases changed <;> decide +kernel
  obtain ⟨ordered,pairs⟩ := Bool.and_eq_true_iff.mp scan
  exact ⟨fun e he => of_decide_eq_true (List.all_eq_true.mp ordered e he),
     fun e he d hd apart => (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp pairs e he) d hd)).resolve_left apart⟩

theorem same_supports : (lift (edges false)).map (List.map Prod.fst) =
    (lift (edges true)).map (List.map Prod.fst) := rfl

private theorem no_model : ¬ (plain (edges false)).Satisfiable := by
  rintro ⟨a,model⟩
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
    simp [plain,edges,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,h0,h1,h2,h3] at model

private theorem has_model : (plain (edges true)).Satisfiable :=
  ⟨fun _ => true,by decide +kernel⟩

theorem third_pin_changes_answer (changed : Bool) : check (lift (edges changed),pins) = changed := by
  cases changed
  · exact Bool.eq_false_iff.mpr (fun YES => no_model ((lifted_check_exact (paired_proper false)).mp YES))
  · exact (lifted_check_exact (paired_proper true)).mpr has_model

theorem all_short_without_units (changed : Bool) :
    ∀ r ∈ (lift (edges changed)).restrictList pins,r.length = 2 := by
  have scan : ((lift (edges changed)).restrictList pins).all (fun r => decide (r.length = 2)) = true := by
    cases changed <;> decide +kernel
  exact fun r used => of_decide_eq_true (List.all_eq_true.mp scan r used)

theorem all_two_pin_checks_open (changed : Bool) {ps : Clause Nat} (few : ps.length ≤ 2) :
    check (lift (edges changed),ps) = true :=
  check_at_most_two (lift_linear (paired_proper changed)) few

theorem least_pin_count :
    IsLeast {k : Nat | ∃ (f : CNF Nat) (ps : Clause Nat),
      HornPair.LinearThree f ∧ (ps.map Prod.fst).Nodup ∧ ps.length = k ∧ check (f,ps) = false} 3 := by
  constructor
  · exact ⟨lift (edges false),pins,lift_linear (paired_proper false),by decide +kernel,rfl,third_pin_changes_answer false⟩
  · rintro n ⟨f,ps,linear,_,len,dead⟩
    by_contra! small
    have live := check_at_most_two linear (pins := ps) (by omega)
    exact Bool.false_ne_true (dead.symm.trans live)

theorem binary_conflict_needs_six {f : CNF Nat} {ps : Clause Nat} (shape : HornPair.LinearThree f)
    (pairs : ∀ r ∈ kept f ps,r.length = 2) (refutes : check (f,ps) = false) :
    6 ≤ f.length := by
  by_contra! few
  let k := kept f ps
  have subset : k ⊆ f.restrictList ps := fun _ h => (List.mem_filter.mp h).1
  have before := cofactor_linear shape ps
  have linear : Linear k.toFinset := fun r hr s hs apart =>
    before r (List.mem_toFinset.mpr (subset (List.mem_toFinset.mp hr)))
      s (List.mem_toFinset.mpr (subset (List.mem_toFinset.mp hs))) apart
  have sizes (r : Clause Nat) (hr : r ∈ k.toFinset) : 2 ≤ (support r).card ∧ (support r).card ≤ 3 := by
    have h := List.mem_toFinset.mp hr
    rw [support_length_of_residual shape (subset h),pairs r h]
    decide
  have count : k.toFinset.card ≤ 5 := by
    have trim : k.length ≤ (f.restrictList ps).length := List.length_filter_le ..
    exact (List.toFinset_card_le k).trans (trim.trans ((CNF.length_restrictList_le f ps).trans (by omega)))
  have positive := (check_exact f ps).mpr ((sat_toFinset k).mp (at_most_five_sat linear sizes count))
  exact Bool.false_ne_true (refutes.symm.trans positive)

theorem least_source_count_without_units :
    IsLeast {k : Nat | ∃ (f : CNF Nat) (ps : Clause Nat), HornPair.LinearThree f ∧
      f.length = k ∧ (∀ r ∈ kept f ps,r.length = 2) ∧ check (f,ps) = false} 6 := by
  constructor
  · exact ⟨lift (edges false),pins,lift_linear (paired_proper false),rfl,
      fun r used => all_short_without_units false r (List.mem_filter.mp used).1,third_pin_changes_answer false⟩
  · rintro n ⟨f,ps,shape,rfl,pairs,refutes⟩
    exact binary_conflict_needs_six shape pairs refutes

theorem same_two_pin_frame :
    kept (Ring.Controls.fixture false) Ring.Controls.pins = kept (Ring.Controls.fixture true) Ring.Controls.pins := by
  decide +kernel

theorem opposite_full_two_pin_answers :
    check (Ring.Controls.fixture false,Ring.Controls.pins) = true ∧
    check (Ring.Controls.fixture true,Ring.Controls.pins) = true ∧
    ¬ (Ring.Controls.fixture false |>.restrictList Ring.Controls.pins).Satisfiable ∧
    (Ring.Controls.fixture true |>.restrictList Ring.Controls.pins).Satisfiable := by
  refine ⟨two_pin_check (Ring.Controls.fixtures_linear false) 0 1 false false,
    two_pin_check (Ring.Controls.fixtures_linear true) 0 1 false false,Ring.Controls.original_pins_impossible,?_⟩
  exact (Ring.solvePinned_exact (Ring.Controls.paired_solve true)).mp rfl

end CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.ThreePin.Controls
