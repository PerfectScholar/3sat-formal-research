import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary

open Cslib.Logic.PL
open TwoTerminal (Names)

set_option maxRecDepth 21000
set_option maxHeartbeats 50000000

private def evenArm : Formula :=
  [[(0,false),(1,false),(4,true)],
   [(2,false),(3,true),(5,false)],
   [(6,true),(7,false),(8,false)],
   [(0,false),(2,true),(6,true)],
   [(1,true),(3,true),(7,false)],
   [(4,true),(5,true),(8,true)],
   [(0,true),(3,false),(8,false)],
   [(1,false),(5,false),(6,true)],
   [(4,false),(2,true),(7,false)],
   [(0,false),(5,false),(7,false)],
   [(1,false),(2,false),(8,false)],
   [(4,true),(3,true),(6,false)]]

private def oddArm : Formula :=
  [[(0,false),(1,false),(4,true)],
   [(2,false),(3,false),(5,true)],
   [(6,false),(7,true),(8,false)],
   [(0,true),(2,false),(6,true)],
   [(1,false),(3,true),(7,false)],
   [(4,false),(5,true),(8,true)],
   [(0,true),(3,true),(8,false)],
   [(1,true),(5,false),(6,false)],
   [(4,false),(2,true),(7,false)],
   [(0,true),(5,false),(7,true)],
   [(1,false),(2,false),(8,false)],
   [(4,true),(3,false),(6,false)]]

private def placeRight (f : Formula) : Formula := f.relabel (fun x => if x < 4 then x else x+5)

private def agreeCase : Formula := evenArm ++ placeRight evenArm
private def conflictCase : Formula := evenArm ++ placeRight oddArm
private def oddCase : Formula := oddArm ++ placeRight oddArm
private def ports : Pins := (0,1,2,3)

theorem matched_four_supports :
    agreeCase.map (List.map Prod.fst) = conflictCase.map (List.map Prod.fst) := rfl

theorem phase_scan_bound {q : Query} {s : Names} (chosen : s ∈ selected q) :
    phases.length * (ClosedComponentSqueeze.assignments 8 s).length ≤ 2048 := by
  have small : OneBoundary.fits s = true := (List.mem_filter.mp chosen).2
  have cap : 2 ^ s.length ≤ 256 :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (of_decide_eq_true small)
  rw [OneBoundary.arm_word_count small]
  exact Nat.mul_le_mul_left 8 cap

theorem four_control_sat : agreeCase.NAESatisfiable := by
  let witness (v : Nat) : Bool :=
    let x := if v < 9 then v else v-5
    (142 : Nat).testBit (if x == 2 then 3 else if x == 3 then 4 else if x == 4 then 2 else x)
  exact ⟨witness,rfl⟩

private theorem evenArm_models (a : Nat → Bool) (model : evenArm.evalNAE a = true) :
    even (portValues (pinNames ports) a) = true := by
  change (!((a 0 ^^ a 1) ^^ (a 2 ^^ a 3))) = true
  simp only [evenArm,CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] at model
  generalize a 0 = b0 at model ⊢
  generalize a 1 = b1 at model ⊢
  generalize a 2 = b2 at model ⊢
  generalize a 3 = b3 at model ⊢
  generalize a 4 = b4 at model
  generalize a 5 = b5 at model
  generalize a 6 = b6 at model
  generalize a 7 = b7 at model
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all <;>
    cases b4 <;> simp_all <;> cases b5 <;> simp_all <;> cases b6 <;> simp_all <;>
    cases b7 <;> simp_all

private theorem oddArm_models (a : Nat → Bool) (model : oddArm.evalNAE a = true) :
    even (portValues (pinNames ports) a) = false := by
  change (!((a 0 ^^ a 1) ^^ (a 2 ^^ a 3))) = false
  simp only [oddArm,CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] at model
  generalize a 0 = b0 at model ⊢
  generalize a 1 = b1 at model ⊢
  generalize a 2 = b2 at model ⊢
  generalize a 3 = b3 at model ⊢
  generalize a 4 = b4 at model
  generalize a 5 = b5 at model
  generalize a 6 = b6 at model
  generalize a 7 = b7 at model
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all <;>
    cases b4 <;> simp_all <;> cases b5 <;> simp_all <;> cases b6 <;> simp_all <;>
    cases b7 <;> simp_all

theorem four_control_unsat : ¬ conflictCase.NAESatisfiable := by
  rintro ⟨a,model⟩
  have parts : evenArm.evalNAE a = true ∧ (placeRight oddArm).evalNAE a = true := by
    simp only [conflictCase,CNF.evalNAE,CNF.eval_append,Bool.and_eq_true] at model ⊢
    exact ⟨⟨model.1.1,model.2.1⟩,⟨model.1.2,model.2.2⟩⟩
  have right : oddArm.evalNAE (a ∘ fun x => if x < 4 then x else x+5) = true := by
    simpa only [placeRight,CNF.evalNAE_relabel] using parts.2
  have yes := evenArm_models _ parts.1
  have no := oddArm_models _ right
  change even (portValues (pinNames ports) a) = false at no
  exact Bool.noConfusion (no.symm.trans yes)

private def pick (f : Formula) : Option Pins :=
  (quadruples f).find? (fun p => (inspect (f,p)).isSome)

private def replay :=
  (ThreeBoundary.advance agreeCase,ThreeBoundary.advance conflictCase,pick agreeCase,pick conflictCase,
   (advance agreeCase).map (fun f => (f.length,f.vars.length,f.numVars)),
   advance conflictCase,solve agreeCase,solve conflictCase)

#guard (selected (agreeCase,ports)).length == 2
#guard (privateNames (selected (agreeCase,ports))).length == 10
#guard profile (agreeCase,ports) (selected (agreeCase,ports)) == evenMask
#guard profile (conflictCase,ports) (selected (conflictCase,ports)) == emptyMask
#guard inspect (oddCase,ports) == none
#guard inspect (parityGadget,ports) == none

#eval show IO Unit from do
  let observed := replay
  unless observed == (none,none,some ports,some ports,some (8,24,6),some [[]],some true,some false) do
    throw (IO.userError (reprStr observed))
  IO.println (reprStr observed)

#print axioms matched_four_supports
#print axioms phase_scan_bound
#print axioms four_control_sat
#print axioms four_control_unsat

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary
