import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoScaffold

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso

open Cslib.Logic.PL

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def sector (p q t x y : Nat) (sign : Bool) : CNF Nat :=
  [[(p,true),(q,true),(t,sign)],[(p,true),(q,true),(t,false)],
   [(p,false),(q,false),(t,true)],[(p,false),(q,false),(t,false)],
   [(t,true),(x,true),(y,true)]]

private def equalWire (x y : Nat) : CNF Nat :=
  [[(x,false),(y,true)],[(x,true),(y,false)]]

def fixture (first : Bool) : CNF Nat :=
  sector 0 1 2 3 4 first ++ sector 5 6 7 8 9 true ++ sector 10 11 12 13 14 true ++
    equalWire 1 5 ++ equalWire 6 10 ++ equalWire 11 0

theorem boundary_pins_alone_leave_a_ternary :
    ∀ a b : Bool, [(2,true),(3,true),(4,true)] ∈
      (sector 0 1 2 3 4 true).restrictList [(0,a),(1,b)] := by
  intro a b
  cases a <;> cases b <;> decide +kernel

private theorem sector_opposite {p q t x y : Nat} {a : Nat → Bool}
    (solved : (sector p q t x y true).eval a = true) : a p ≠ a q := by
  intro eq
  have all := (CNF.eval_eq_true_iff a _).mp solved
  cases ap : a p <;> cases tVal : a t
  · have bad := all [(p,true),(q,true),(t,true)] (by simp [sector])
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,← eq,ap,tVal] at bad
  · have bad := all [(p,true),(q,true),(t,false)] (by simp [sector])
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,← eq,ap,tVal] at bad
  · have bad := all [(p,false),(q,false),(t,true)] (by simp [sector])
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,← eq,ap,tVal] at bad
  · have bad := all [(p,false),(q,false),(t,false)] (by simp [sector])
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,← eq,ap,tVal] at bad

private theorem wire_forces {x y : Nat} {a : Nat → Bool}
    (solved : (equalWire x y).eval a = true) : a x = a y := by
  cases hx : a x <;> cases hy : a y <;>
    simp [equalWire,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,hx,hy] at solved ⊢

private theorem no_three (x y z : Bool) : x ≠ y → x ≠ z → y ≠ z → False := by
  cases x <;> cases y <;> cases z <;> decide

private theorem fixture_no : ¬ (fixture true).Satisfiable := by
  rintro ⟨a,solved⟩
  have all := (CNF.eval_eq_true_iff a _).mp solved
  have subs (part : CNF Nat) (included : part ⊆ fixture true) : part.eval a = true :=
    (CNF.eval_eq_true_iff a _).mpr fun row hr => all row (included hr)
  have l := sector_opposite (subs (sector 0 1 2 3 4 true) (fun _ hr => by simp [fixture,hr]))
  have m := sector_opposite (subs (sector 5 6 7 8 9 true) (fun _ hr => by simp [fixture,hr]))
  have r := sector_opposite (subs (sector 10 11 12 13 14 true) (fun _ hr => by simp [fixture,hr]))
  have one := wire_forces (subs (equalWire 1 5) (fun _ hr => by simp [fixture,hr]))
  have two := wire_forces (subs (equalWire 6 10) (fun _ hr => by simp [fixture,hr]))
  have three := wire_forces (subs (equalWire 11 0) (fun _ hr => by simp [fixture,hr]))
  rw [one] at l
  rw [two] at m
  rw [three] at r
  exact no_three _ _ _ l (Ne.symm r) m

private theorem fixture_answer (sign : Bool) : ∃ b, attempt (fixture sign) = some b := by
  have found : (compile (fixture sign)).isSome = true := by cases sign <;> decide +kernel
  cases h : compile (fixture sign) with
  | none => simp [h] at found
  | some g => exact ⟨Cslib.Complexity.TwoSAT.solve g,by simp [attempt,h]⟩

theorem cyclic_scaffold_contrast : attempt (fixture false) = some true ∧ attempt (fixture true) = some false := by
  obtain ⟨p,positive⟩ := fixture_answer false
  obtain ⟨q,negative⟩ := fixture_answer true
  have yes : (fixture false).Satisfiable :=
    ⟨fun v => ([3,4,6,7,8,9,10,12,13,14] : List Nat).contains v,by decide +kernel⟩
  have right : q = false := Bool.eq_false_iff.mpr fun ok => fixture_no ((attempt_exact negative).mp ok)
  exact ⟨positive.trans (congrArg some ((attempt_exact positive).mpr yes)),negative.trans (congrArg some right)⟩

theorem old_chain_contrast {m : Nat} (large : 3 ≤ m) :
    SourceBackdoor.attempt (SourceBackdoor.chain m) = none ∧ attempt (SourceBackdoor.chain m) = some true :=
  ⟨SourceBackdoor.chain_declines large,old_chain_accepted m⟩

theorem third_port_declines :
    attempt (fixture false ++ [[(3,true)]]) = none ∧
      (fixture false ++ [[(3,true)]]).Satisfiable := by
  exact ⟨by decide +kernel,
    ⟨fun v => ([3,4,6,7,8,9,10,12,13,14] : List Nat).contains v,by decide +kernel⟩⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
