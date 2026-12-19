import ResidualLinearSevenBinary
import ResidualLinearSevenProbeControls

namespace CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Controls

open Cslib.Logic.PL DistinctSupports

set_option maxRecDepth 16000
set_option maxHeartbeats 7100000

def fixture (flipped : Bool) : CNF Nat :=
  [[(0,true),(1,true),(8,true)],
   [(0,true),(2,true),(5,false)],[(1,true),(2,false),(6,false)],
   [(8,false),(2,false),(7,false)],[(1,true),(3,false),(5,true)],
   [(8,false),(4,false),(5,true)],[(0,true),(6,true),(7,true)],
   [(2,!flipped),(3,true),(4,true)]]

abbrev pins := twoPins 0 1 false false

theorem fixtures_linear (flipped : Bool) : HornPair.LinearThree (fixture flipped) := by
  let f := fixture flipped
  have rows : f.all (fun r => decide (r.length = 3 ∧ (support r).card = 3)) = true := by
    cases flipped <;> decide +kernel
  have overlaps : f.all (fun r => f.all (fun t => decide (r = t ∨ ((support r) ∩ support t).card ≤ 1))) = true := by
    cases flipped <;> decide +kernel
  exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp rows r hr),fun r hr t ht ne =>
    (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp overlaps r hr) t ht)).resolve_left ne⟩

theorem sign_pair_support :
    (fixture false).map (List.map Prod.fst) = (fixture true).map (List.map Prod.fst) := rfl

theorem eight_rows (flipped : Bool) : (fixture flipped).length = 8 := rfl

theorem unit_persists (flipped : Bool) : [(8,true)] ∈ (fixture flipped).restrictList pins := by
  cases flipped <;> decide +kernel

theorem original_has_model : (fixture false).Satisfiable :=
  ⟨fun v => v == 0 || v == 1 || v == 2,by decide +kernel⟩

theorem flipped_model :
    ∃ a : Nat → Bool, (fixture true).eval a = true ∧ a 0 = false ∧ a 1 = false :=
  ⟨fun v => v == 7 || v == 8,by decide +kernel⟩

theorem binary_misses_both (flipped : Bool) : refutes (fixture flipped,pins) = false := by
  cases flipped <;> decide +kernel

theorem one_wide_separates (flipped : Bool) : SevenProbe.refutes (fixture flipped,pins) = !flipped := by
  cases flipped <;> decide +kernel

theorem original_pins_impossible : ¬ ((fixture false).restrictList pins).Satisfiable :=
  SevenProbe.refutes_sound (one_wide_separates false)

theorem seven_separates (flipped : Bool) :
    refutes (LinearPivotUnitBinary.Controls.fixture flipped,pins) = !flipped := by
  cases flipped <;> decide +kernel

def missedWithUnit : Set Nat := {n | ∃ f : CNF Nat, f.length = n ∧ HornPair.LinearThree f ∧ f.Satisfiable ∧
  ∃ (u v : Nat) (a b : Bool) (l : Literal Nat), u ≠ v ∧ [l] ∈ f.restrictList (twoPins u v a b) ∧
    ¬ (f.restrictList (twoPins u v a b)).Satisfiable ∧ refutes (f,twoPins u v a b) = false}

theorem eight_is_minimum : IsLeast missedWithUnit 8 := by
  constructor
  · exact ⟨fixture false,eight_rows false,fixtures_linear false,original_has_model,
      0,1,false,false,(8,true),by decide,unit_persists false,original_pins_impossible,binary_misses_both false⟩
  · rintro _ ⟨f,rfl,shape,_,u,v,a,b,l,_,_,unsat,miss⟩
    by_contra small
    have hit := (refutes_exact_of_seven shape (by omega) u v a b).mpr unsat
    exact Bool.false_ne_true (miss.symm.trans hit)

end CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Controls
