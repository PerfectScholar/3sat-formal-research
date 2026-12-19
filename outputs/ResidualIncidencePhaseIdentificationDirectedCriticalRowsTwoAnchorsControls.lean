import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsEntry

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.Controls

open Cslib.Logic.PL Cslib.Complexity
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 19500
set_option maxHeartbeats 3500000

def gate : Rows := [[(0,false),(2,true)],[(1,false),(2,true)],[(0,true),(1,true),(2,false)]]

def small : Rows := gate ++ [[(2,true),(0,true),(3,true)],[(2,false),(1,true),(4,true)]]

def wide : Rows := gate ++ [[(2,true),(3,true),(4,true)]]

def indices : Index := (2,0,1)

def orWord : Word := ((false,true),(true,true))

def four : Rows := [[(0,true),(1,true),(3,true),(4,true)]]

private theorem gate_value (a : Nat → Bool) : gate.eval a = true ↔ a 2 = (a 0 || a 1) := by
  cases x : a 0 <;> cases z : a 1 <;> cases y : a 2 <;>
    simp [gate,CNF.eval_cons,Clause.eval,Literal.eval,x,z,y]

theorem no_one_anchor (x : Nat) (different : x ≠ 2) (flip : Bool) :
    ¬ Directed.Safe small (x,2,flip) := by
  intro safe
  let low : Nat → Bool := fun v => [3,4].contains v
  let high : Nat → Bool := fun v => if x = 0 then [1,2,3,4].contains v else [0,2,3,4].contains v
  have lowModel : small.eval low = true := by decide +kernel
  have highModel : small.eval high = true := by
    by_cases hx : x = 0
    · simpa [high,hx] using (show small.eval (fun v => [1,2,3,4].contains v) = true by decide +kernel)
    · simpa [high,hx] using (show small.eval (fun v => [0,2,3,4].contains v) = true by decide +kernel)
  have highBit : (high 0 || high 1) = true := by by_cases hx : x = 0 <;> simp [high,hx]
  have same : low x = high x := by
    by_cases hx : x = 0
    · subst x
      rfl
    · simp [low,high,hx,different]
  have preserves (a : Nat → Bool) (model : small.eval a = true) :
      signedValue (a x) flip = (a 0 || a 1) := by
    have copied := safe a model
    rw [small,CNF.eval_append,Bool.and_eq_true_iff] at copied
    have observation := (gate_value _).mp copied.1
    simpa [move] using observation
  have atLow : signedValue (low x) flip = false := preserves low lowModel
  have atHigh : signedValue (high x) flip = true := (preserves high highModel).trans highBit
  exact Bool.false_ne_true (atLow.symm.trans ((congrArg (fun b => signedValue b flip) same).trans atHigh))

theorem old_width_projection_also_works : (WidthDescent.offer small 2).isSome = true := by decide +kernel

theorem nonlinear_offer_works :
    pick small (reports small) indices = some orWord ∧
      offer small (reports small) indices = some [[(0,true),(1,true),(3,true)],[(0,false),(1,true),(4,true)]] := by
  constructor
  · exact beq_iff_eq.mp (by decide +kernel)
  · exact beq_iff_eq.mp (by decide +kernel)

theorem scan_finds_offer : (next small).isSome = true := by
  cases hit : next small with
  | none =>
    have inList : indices ∈ triples (small.vars.dedup) :=
      List.mem_flatMap.mpr ⟨2,by decide +kernel,List.mem_flatMap.mpr
        ⟨0,by decide +kernel,List.mem_map.mpr ⟨1,by decide +kernel,rfl⟩⟩⟩
    have missing := List.findSome?_eq_none_iff.mp hit indices inList
    rw [nonlinear_offer_works.2] at missing
    cases missing
  | some _ => rfl

theorem wide_overwrite_safe : Safe wide (indices,orWord) := by
  intro a model
  have gateModel : gate.eval a = true := by
    rw [wide,CNF.eval_append,Bool.and_eq_true_iff] at model
    exact model.1
  have v := (gate_value a).mp gateModel
  have read : readBit orWord (a 0) (a 1) = (a 0 || a 1) := by
    cases a 0 <;> cases a 1 <;> rfl
  have untouched : Function.update a 2 (readBit orWord (a 0) (a 1)) = a :=
    by rw [read,← v,Function.update_eq_self]
  change wide.eval (Function.update a 2 (readBit orWord (a 0) (a 1))) = true
  rw [untouched]
  exact model

theorem width_test_rejects_genuine_four :
    fitsWidth wide (indices,orWord) = false ∧
      pick wide (reports wide) indices = none ∧ rewrite wide (indices,orWord) = four := by
  exact ⟨by decide +kernel,by decide +kernel,beq_iff_eq.mp (by decide +kernel)⟩

private theorem absent_from_three {r : Clause'} (width : r.length ≤ 3) :
    ∃ v ∈ ([0,1,3,4] : List Nat), v ∉ r.map Prod.fst := by
  by_contra no
  push Not at no
  have sub : ([0,1,3,4] : List Nat).toFinset ⊆ (r.map Prod.fst).toFinset := by
    intro x used
    exact List.mem_toFinset.mpr (no x (List.mem_toFinset.mp used))
  have count := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  have lower : 4 ≤ r.length := by simpa using count
  omega

theorem genuine_four_projection_needs_width_four :
    ¬ ∃ g : Rows,(∀ r ∈ g,r.length ≤ 3) ∧
      ∀ a : Nat → Bool,g.eval a = true ↔ ∃ b,wide.eval (Function.update a 2 b) = true := by
  rintro ⟨g,thin,policy⟩
  have proj (a : Nat → Bool) : g.eval a = true ↔ four.eval a = true := by
    rw [← width_test_rejects_genuine_four.2.2]
    exact (policy a).trans (rewrite_projects (by decide) (by decide) wide_overwrite_safe a).symm
  let zero : Nat → Bool := fun _ => false
  have no : ¬ g.eval zero = true := fun on => Bool.false_ne_true
    ((show four.eval zero = false by decide +kernel).symm.trans ((proj zero).mp on))
  obtain ⟨r,hr,off⟩ := bad_row no
  obtain ⟨v,live,fresh⟩ := absent_from_three (thin r hr)
  let a := Function.update zero v true
  have on : four.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    obtain rfl := List.mem_singleton.mp used
    have present : (v,true) ∈ ([(0,true),(1,true),(3,true),(4,true)] : Clause') := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at live ⊢
      rcases live with rfl | rfl | rfl | rfl <;> decide
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),present,by simp [a]⟩
  have row := (CNF.eval_eq_true_iff ..).mp ((proj a).mpr on) r hr
  obtain ⟨l,hl,lTrue⟩ := (Clause.eval_eq_true_iff ..).mp row
  have neq : l.1 ≠ v := by
    intro same
    have here : l.1 ∈ r.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hl
    exact fresh (same ▸ here)
  have unchanged : a l.1 = zero l.1 := Function.update_of_ne neq true zero
  have falseBefore : r.eval zero = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,unchanged.symm.trans lTrue⟩
  exact Bool.false_ne_true (off.symm.trans falseBefore)

#print axioms no_one_anchor
#print axioms old_width_projection_also_works
#print axioms nonlinear_offer_works
#print axioms scan_finds_offer
#print axioms wide_overwrite_safe
#print axioms width_test_rejects_genuine_four
#print axioms genuine_four_projection_needs_width_four

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.Controls
