import ResidualColourNeighbourhoodBoundaryNAETwoBoundaryNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.TwoBoundary

open Cslib.Logic.PL

set_option maxRecDepth 23000
set_option maxHeartbeats 70000000

private def arm : Formula :=
  [[(0,false),(1,true),(2,true)],[(3,false),(4,true),(5,true)],[(6,true),(7,true),(8,true)],
   [(0,true),(3,true),(6,true)],[(1,true),(4,true),(7,true)],[(2,true),(5,true),(8,true)],
   [(0,true),(4,true),(8,true)],[(1,true),(5,true),(6,true)],[(2,true),(3,true),(7,true)],
   [(0,true),(5,true),(7,true)],[(1,true),(3,true),(8,true)],[(2,true),(4,true),(6,true)]]

private def flipped : Formula :=
  arm.map (List.map (fun (x,b) => (x, if x == 1 then !b else b)))

private def placeRight (f : Formula) : Formula :=
  f.relabel (fun x => if x < 2 then x else x+7)

private def agreeCase : Formula := arm ++ placeRight arm
private def conflictCase : Formula := arm ++ placeRight flipped

private def equalRow : Formula := [[(0,true),(1,false)]]
private def oppositeRow : Formula := [[(0,true),(1,true)]]

theorem matched_supports :
    agreeCase.map (List.map Prod.fst) = conflictCase.map (List.map Prod.fst) := rfl

theorem arm_equal (a : Nat → Bool) (h : arm.evalNAE a = true) : a 0 = a 1 := by
  simp only [arm,CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] at h
  generalize a 0 = b0 at h ⊢
  generalize a 1 = b1 at h ⊢
  generalize a 2 = b2 at h
  generalize a 3 = b3 at h
  generalize a 4 = b4 at h
  generalize a 5 = b5 at h
  generalize a 6 = b6 at h
  generalize a 7 = b7 at h
  generalize a 8 = b8 at h
  cases b0 <;> cases b1 <;> simp_all
  all_goals (cases b2 <;> simp_all)
  all_goals (cases b3 <;> simp_all)
  all_goals (cases b4 <;> simp_all)
  all_goals (cases b5 <;> simp_all)
  all_goals (cases b6 <;> simp_all)
  all_goals (cases b7 <;> simp_all)

private theorem flipped_opposite (a : Nat → Bool) (h : flipped.evalNAE a = true) : a 0 ≠ a 1 := by
  have flip : flipped.evalNAE a = arm.evalNAE (fun x => if x == 1 then !(a x) else a x) := by
    simp [arm,flipped,CNF.evalNAE,Literal.eval]
  have eq := arm_equal _ (flip ▸ h)
  change a 0 = !(a 1) at eq
  cases h1 : a 1 <;> simp_all

#guard (selected (agreeCase,(0,1))).length == 2
#guard (selected (conflictCase,(0,1))).length == 2
#guard inspect (arm,(0,1)) == some equalRow
#guard inspect (placeRight flipped,(0,1)) == some oppositeRow

private def replay : Option Formula × Option Formula × Option Formula × Option Formula × Option Bool × Option Bool :=
  (OneBoundary.advance agreeCase, OneBoundary.advance conflictCase, advance agreeCase, advance conflictCase,
    solve agreeCase, solve conflictCase)

#guard replay == (none,none,some equalRow,some [[]],some true,some false)
#eval replay

theorem matched_parity_answers : agreeCase.NAESatisfiable ∧ ¬ conflictCase.NAESatisfiable := by
  refine ⟨⟨fun x => (71 : Nat).testBit (if x < 9 then x else x-7),rfl⟩,?_⟩
  rintro ⟨a,h⟩
  have hs : arm.evalNAE a = true ∧ (placeRight flipped).evalNAE a = true := by
    simp only [conflictCase,CNF.evalNAE,CNF.eval_append,Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩
  have hr : flipped.evalNAE (a ∘ fun x => if x < 2 then x else x+7) = true := by
    simpa only [placeRight,CNF.evalNAE_relabel] using hs.2
  have opposite := flipped_opposite _ hr
  change a 0 ≠ a 1 at opposite
  exact opposite (arm_equal a hs.1)

#print axioms matched_supports
#print axioms arm_equal
#print axioms matched_parity_answers

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.TwoBoundary
