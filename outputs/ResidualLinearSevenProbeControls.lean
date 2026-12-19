import ResidualLinearSevenProbe
import ResidualLinearTwoPinRingControls

namespace CanonicalResidual.LinearTwoPinMinimum.SevenProbe.Controls

open Cslib.Logic.PL DistinctSupports

set_option maxRecDepth 15000
set_option maxHeartbeats 6800000

abbrev pivotFixture := LinearPivotUnitBinary.Controls.fixture
abbrev ringFixture := Ring.Controls.fixture
abbrev pins := Ring.Controls.pins

theorem seven_sign_pair (flipped : Bool) :
    refutes (pivotFixture flipped,pins) = !flipped := by
  cases flipped <;> decide +kernel

theorem eight_missed (flipped : Bool) : refutes (ringFixture flipped,pins) = false := by
  cases flipped <;> decide +kernel

def anchoredRing (flipped : Bool) : CNF Nat :=
  [(0,true),(1,true),(8,true)] :: ringFixture flipped

theorem anchored_linear (flipped : Bool) : HornPair.LinearThree (anchoredRing flipped) := by
  let anchor : Row := [(0,true),(1,true),(8,true)]
  have anchorWidth : anchor.length = 3 ∧ (support anchor).card = 3 := by decide +kernel
  have h := Ring.Controls.fixtures_linear flipped
  have cross : ∀ s ∈ ringFixture flipped, ((support anchor) ∩ support s).card ≤ 1 := by
    have checked : (ringFixture flipped).all (fun s => decide (((support anchor) ∩ support s).card ≤ 1)) = true := by
      cases flipped <;> decide +kernel
    exact fun s hs => of_decide_eq_true (List.all_eq_true.mp checked s hs)
  change HornPair.LinearThree (anchor :: ringFixture flipped)
  refine ⟨fun r hr => ?_,fun r hr s hs distinct => ?_⟩
  · rcases List.mem_cons.mp hr with rfl | row
    · exact anchorWidth
    · exact h.1 r row
  · rcases List.mem_cons.mp hr with rfl | left <;> rcases List.mem_cons.mp hs with rfl | right
    · contradiction
    · exact cross s right
    · rw [Finset.inter_comm]
      exact cross r left
    · exact h.2 r left s right distinct

theorem anchored_unit (flipped : Bool) : [(8,true)] ∈ (anchoredRing flipped).restrictList pins := by
  cases flipped <;> decide +kernel

theorem anchored_same_unsigned :
    (anchoredRing false).map (List.map Prod.fst) = (anchoredRing true).map (List.map Prod.fst) := rfl

theorem anchored_nine (flipped : Bool) : (anchoredRing flipped).length = 9 := rfl

theorem anchored_original_has_model : (anchoredRing false).Satisfiable :=
  ⟨fun v => v == 0 || v == 1 || v == 2,by decide +kernel⟩

theorem anchored_still_conflicts : ¬ (anchoredRing false |>.restrictList pins).Satisfiable := by
  have split : (anchoredRing false).restrictList pins = [(8,true)] :: (ringFixture false).restrictList pins := by
    decide +kernel
  rw [split]
  rintro ⟨a,yes⟩
  rw [CNF.eval_cons] at yes
  exact Ring.Controls.original_pins_impossible ⟨a,(Bool.and_eq_true_iff.mp yes).2⟩

theorem anchored_flipped_extends : ∃ a : Nat → Bool, (anchoredRing true).eval a = true ∧ a 0 = false ∧ a 1 = false :=
  ⟨fun v => decide (2 ≤ v),by decide +kernel⟩

theorem anchored_both_missed (flipped : Bool) : refutes (anchoredRing flipped,pins) = false := by
  cases flipped <;> decide +kernel

end CanonicalResidual.LinearTwoPinMinimum.SevenProbe.Controls
