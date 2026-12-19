import ResidualCyclicWindowImplicationBarrier
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)

private def pins {k : Nat} (a : Fin k → Bool) : Formula :=
  (List.finRange k).map (fun i => [(i.val,a i)])

private theorem pins_eval {k : Nat} (a : Fin k → Bool) (model : Nat → Bool) :
    (pins a).eval model = true ↔ ∀ i, model i.val = a i := by
  simp [pins,CNF.eval_map_eq_true_iff,Clause.eval_cons,Clause.eval_nil]

/-- Occurrence splitting adds one independent equality class per variable shared by the two sides. -/
def crossingTest {k : Nat} (a b : Fin k → Bool) : CopyQuery := presentCopies (pins a ++ pins b)

theorem crossingTest_certificate {k : Nat} (a b : Fin k → Bool) :
    copyCertificate (crossingTest a b) = true := by
  apply copies_certificate
  intro row used
  rcases List.mem_append.mp used with hp | hp
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    change 1 ≤ 3
    decide
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    change 1 ≤ 3
    decide

theorem crossingTest_exact {k : Nat} (a b : Fin k → Bool) :
    (wiredFormula (crossingTest a b)).Satisfiable ↔ a = b := by
  rw [crossingTest,copies_exact]
  constructor
  · rintro ⟨model,hm⟩
    simp only [CNF.eval_append,Bool.and_eq_true,pins_eval] at hm
    exact funext (fun i => (hm.1 i).symm.trans (hm.2 i))
  · rintro rfl
    let model (v : Nat) : Bool := if h : v < k then a ⟨v,h⟩ else false
    have read (i : Fin k) : model i.val = a i := by
      simp only [model,dite_eq_left i.isLt]
    refine ⟨model,?_⟩
    simp only [CNF.eval_append,Bool.and_eq_true,pins_eval]
    exact ⟨read,read⟩

/-- A state that must answer every suffix of pins distinguishes all prefix choices. -/
theorem crossingTest_state_lower {k : Nat} {State : Type} [Fintype State]
    (remember : (Fin k → Bool) → State) (answer : State → (Fin k → Bool) → Bool)
    (exactness : ∀ a b, answer (remember a) b = true ↔ (wiredFormula (crossingTest a b)).Satisfiable) :
    2^k ≤ Fintype.card State := by
  have inject : Function.Injective remember := by
    intro a b same
    have yes := (exactness b b).2 ((crossingTest_exact b b).2 rfl)
    rw [← same] at yes
    exact (crossingTest_exact a b).1 ((exactness a b).1 yes)
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    Fintype.card_le_of_injective remember inject

#print axioms crossingTest_certificate
#print axioms crossingTest_exact
#print axioms crossingTest_state_lower

end CanonicalResidual.SettledCutBarriers.CyclicWindow
