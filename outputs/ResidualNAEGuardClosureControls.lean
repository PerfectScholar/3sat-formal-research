import ResidualNAEGuardClosureNative

namespace CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

def seed (flipped : Bool) : CNF Nat :=
  emit (0,(1,true),(2,true)) ++
    (if flipped then emit (0,(3,true),(2,true)) else emit (0,(2,true),(3,true))) ++
    emit (1,(3,true),(4,true))

def bridge : Arc := (0,(1,true),(3,true))

def target : Arc := (1,(0,true),(4,true))

theorem bridge_at_one : bridge ∈ rounds (setup (seed false)) 1 := by
  decide +kernel

theorem target_requires_second_round :
    target ∉ rounds (setup (seed false)) 1 ∧ target ∈ rounds (setup (seed false)) 2 := by
  decide +kernel

theorem target_in_closure : target ∈ closure (seed false) := by
  have fuel : 2 ≤ (catalog (seed false)).length := by decide +kernel
  exact rounds_increasing (setup (seed false)) fuel target_requires_second_round.2

def witness (v : Nat) : Bool := decide (v < 3)

theorem broken_witness :
    (seed true).eval witness = true ∧ (emit target).eval witness = false := by
  decide +kernel

theorem old_equalities_miss_target :
    (aggregate (seed false)).eval witness = true ∧ (emit target).eval witness = false := by
  decide +kernel

attribute [local irreducible] closure emit in
theorem broken_target_never_learned : target ∉ closure (seed true) := by
  intro h
  have all : (materialize (closure (seed true))).eval witness = true :=
    closure_entails broken_witness.1
  have obtained : (emit target).eval witness = true :=
    (CNF.eval_flatMap_eq_true_iff ..).mp all target h
  exact Bool.noConfusion (broken_witness.2.symm.trans obtained)

def pins : CNF Nat := [[(0,true)],[(1,true)],[(4,false)]]

theorem pinned_contrast : ¬ (pins ++ seed false : CNF Nat).Satisfiable ∧
    (pins ++ seed true : CNF Nat).Satisfiable := by
  constructor
  · rintro ⟨a,good⟩
    rw [CNF.eval_append,Bool.and_eq_true] at good
    have pin0 := (CNF.eval_eq_true_iff ..).mp good.1 [(0,true)] (by simp [pins])
    have pin1 := (CNF.eval_eq_true_iff ..).mp good.1 [(1,true)] (by simp [pins])
    have pin4 := (CNF.eval_eq_true_iff ..).mp good.1 [(4,false)] (by simp [pins])
    have all := closure_entails good.2
    have forced := (CNF.eval_flatMap_eq_true_iff ..).mp all target target_in_closure
    simp [Clause.eval_cons,Literal.eval] at pin0 pin1 pin4
    simp [target,emit,NAEMotif.nae_eval,NAEMotif.neg,NAEMotif.holds,Literal.eval,pin0,pin1,pin4] at forced
  · exact ⟨witness,by decide +kernel⟩

end CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure.Controls
