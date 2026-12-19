import ResidualSignedChoiceCoreCapacity

/-! Equal maximum matching coverage can still force different CNF answers. -/
namespace CanonicalResidual.SignedChoice

open Cslib.Logic.PL
open CanonicalResidual.TwoTerminal.ThreeBoundaryNeutral (table)

abbrev Reservation := List (Nat × Literal Nat)

def sameRowBad : Reservation :=
  [(0,(0,false)),(4,(1,true)),(5,(2,false)),(1,(3,true)),(11,(4,true)),(7,(5,true)),
    (3,(6,false)),(2,(7,false)),(6,(8,true))]

def sameRowGood : Reservation :=
  [(0,(0,false)),(4,(1,true)),(5,(2,false)),(3,(3,false)),(1,(4,false)),(7,(5,true)),
    (11,(6,true)),(2,(7,false)),(6,(8,true))]

def Reserve (f : CNF Nat) (p : Reservation) : Prop :=
  (p.map Prod.fst).Nodup ∧ (p.map (fun e => e.2.1)).Nodup ∧
  (p.map (fun e => e.2.1)).toFinset = f.distinctVars.toFinset ∧
  ∀ e ∈ p, e.1 < f.length ∧ e.2 ∈ f.getD e.1 []

def Respects (p : Reservation) (a : Nat → Bool) : Prop := ∀ e ∈ p,a e.2.1 = e.2.2

private theorem testReserve {f : CNF Nat} {p : Reservation}
    (checks : p.all (fun e => decide (e.1 < f.length) && (f.getD e.1 []).contains e.2) = true)
    (rows : (p.map Prod.fst).Nodup) (vars : (p.map (fun e => e.2.1)).Nodup)
    (scope : (p.map (fun e => e.2.1)).toFinset = f.distinctVars.toFinset) : Reserve f p := by
  refine ⟨rows,vars,scope,?_⟩
  intro e used
  have ⟨bound,edge⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks e used)
  exact ⟨of_decide_eq_true bound,List.contains_iff_mem.mp edge⟩

theorem reservation_bad_ok : Reserve table sameRowBad := by
  apply testReserve <;> decide +kernel

theorem reservation_good_ok : Reserve table sameRowGood := by
  apply testReserve <;> decide +kernel

theorem same_reserved_rows : (sameRowBad.map Prod.fst).toFinset = (sameRowGood.map Prod.fst).toFinset := by
  decide +kernel

theorem reservation_bad_fails (a : Nat → Bool) (agrees : Respects sameRowBad a) : table.eval a = false := by
  have first : a 1 = true := agrees (4,(1,true)) (by decide)
  have middle : a 3 = true := agrees (1,(3,true)) (by decide)
  have last : a 8 = true := agrees (6,(8,true)) (by decide)
  have present : [(1,false),(3,false),(8,false)] ∈ table := by decide +kernel
  apply Bool.eq_false_iff.mpr
  intro solved
  have impossible := (CNF.eval_eq_true_iff ..).mp solved _ present
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,first,middle,last] at impossible

theorem reservation_good_model :
    ∃ a : Nat → Bool,Respects sameRowGood a ∧ table.eval a = true := by
  let a (v : Nat) := (v == 1) || (v == 5) || (v == 6) || (v == 8)
  have checks : sameRowGood.all (fun e => a e.2.1 == e.2.2) = true := by decide +kernel
  exact ⟨a,fun e used => beq_iff_eq.mp (List.all_eq_true.mp checks e used),by decide +kernel⟩

theorem reservation_example_core :
    table.Nodup ∧ TwoTerminal.SignedIncidence.inside table = [] := by
  decide +kernel

end CanonicalResidual.SignedChoice
