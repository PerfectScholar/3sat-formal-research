import ResidualWidePairOneRowAbsorption
import ResidualWidePairSupportReplay

/-! Hide one conflict of the four-row three-colour obstruction behind two
wide rows. Reinserting their binary consequence changes the actual verdict. -/
namespace CanonicalResidual.WidePairSupport.OneRowAbsorption.Verdict

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (wideRows candidates_exact learned_exact)
open CanonicalResidual.WidePairSupport.Replay (fourChoices fourChoices_unsat)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def mark : Clause Nat := [(0,false),(3,false)]
def left : Clause Nat := [(12,true),(13,true),(14,true)]
def right : Clause Nat := [(15,true),(16,true),(17,true)]
def core : CNF Nat := fourChoices.filter fun r => r != mark && r != mark.reverse
def hidden : CNF Nat := [[(0,false),(12,false)],[(0,false),(15,false)],[(3,false),(13,false)],
  [(3,false),(16,false)],[(14,false),(17,false)],left,right]
def input : CNF Nat := core ++ hidden

theorem width_three : ∀ r ∈ input, r.length ≤ 3 := by
  have widths : input.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  exact fun r seen => of_decide_eq_true (List.all_eq_true.mp widths r seen)

private theorem exclusion {a : Nat → Bool} {x y : Nat} (model : (base input).eval a = true)
    (listed : [(x,false),(y,false)] ∈ base input) (set : a x = true) : a y = false := by
  have hit := (CNF.eval_eq_true_iff ..).mp model _ listed
  simpa [Clause.eval,Literal.eval,set] using hit

theorem two_row_consequence (a : Nat → Bool) (frame : (base input).eval a = true)
    (leftHolds : left.eval a = true) (rightHolds : right.eval a = true) : mark.eval a = true := by
  have blocked (x : a 0 = true) (y : a 3 = true) : False := by
    have no12 : a 12 = false := exclusion frame (by decide +kernel) x
    have no13 : a 13 = false := exclusion frame (by decide +kernel) y
    have no15 : a 15 = false := exclusion frame (by decide +kernel) x
    have no16 : a 16 = false := exclusion frame (by decide +kernel) y
    have yes14 : a 14 = true := by simpa [left,Clause.eval,Literal.eval,no12,no13] using leftHolds
    have yes17 : a 17 = true := by simpa [right,Clause.eval,Literal.eval,no15,no16] using rightHolds
    have no17 : a 17 = false := exclusion frame (by decide +kernel) yes14
    exact Bool.false_ne_true (no17.symm.trans yes17)
  cases x : a 0 <;> cases y : a 3
  · simp [mark,Clause.eval,Literal.eval,x]
  · simp [mark,Clause.eval,Literal.eval,x]
  · simp [mark,Clause.eval,Literal.eval,x,y]
  · exact (blocked x y).elim

theorem existing_learner_finds : mark ∈ TwoClauseConsequences.learned input := by
  apply (learned_exact input mark).mpr
  refine ⟨candidates_exact.mpr ⟨by decide,?_⟩,⟨[0,3].contains,by decide +kernel,by decide +kernel⟩,
    left,by decide +kernel,right,by decide +kernel,?_⟩
  · intro l seen
    rcases List.mem_pair.mp seen with rfl | rfl
    · exact CNF.mem_vars.mpr ⟨[(0,false),(12,false)],by decide +kernel,false,by decide⟩
    · exact CNF.mem_vars.mpr ⟨[(3,false),(13,false)],by decide +kernel,false,by decide⟩
  · intro a model
    rw [TwoClauseConsequences.full,CNF.eval_append,Bool.and_eq_true] at model
    have held := (CNF.eval_eq_true_iff ..).mp model.2
    exact two_row_consequence a model.1 (held left (by simp)) (held right (by simp))

theorem preserves_models (a : Nat → Bool) : (input ++ [mark]).eval a = input.eval a := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro model
    exact (Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm ▸ model)).1
  · intro model
    have frame : (base input).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
    have held (r : Clause Nat) (seen : r ∈ input) := (CNF.eval_eq_true_iff ..).mp model r seen
    have markHolds := two_row_consequence a frame (held left (by decide +kernel)) (held right (by decide +kernel))
    simp [CNF.eval_append,CNF.eval_cons,model,markHolds]

private def controls : List (List Nat) := [[0,3],[0,3,7],[0,3,10],[0,3,14],[0,3,17]]

private theorem controls_checked : (wideRows input).all (fun r => controls.any (fun values =>
    (base input).eval values.contains && r.eval values.contains && !mark.eval values.contains)) = true := by
  decide +kernel

theorem no_single_row {r : Clause Nat} (source : r ∈ wideRows input) : ¬ Consequence input r mark := by
  obtain ⟨values,_,checked⟩ := List.any_eq_true.mp (List.all_eq_true.mp controls_checked r source)
  obtain ⟨pass,negative⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨frame,holds⟩ := Bool.and_eq_true_iff.mp pass
  intro hypothesis
  have hit := hypothesis values.contains frame holds
  simp [hit] at negative

theorem unsat : ¬ input.Satisfiable := by
  rintro ⟨a,model⟩
  have augmented : (input ++ [mark]).eval a = true := (preserves_models a).trans model
  have markTrue := (CNF.eval_eq_true_iff ..).mp augmented mark (List.mem_append_right _ (by simp))
  apply fourChoices_unsat
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r row => ?_⟩
  by_cases same : r = mark
  · exact same.symm ▸ markTrue
  by_cases reverse : r = mark.reverse
  · obtain ⟨c,inMark,yes⟩ := (Clause.eval_eq_true_iff ..).mp markTrue
    exact (Clause.eval_eq_true_iff ..).mpr ⟨c,reverse.symm ▸ List.mem_reverse.mpr inMark,yes⟩
  have lifted : r ∈ core := List.mem_filter.mpr ⟨row,by simp [bne_iff_ne,same,reverse]⟩
  exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_append_left _ lifted)

def verify : IO Unit := do
  let patch := input ++ [mark]
  let before := Capacity.inspect input
  let after := Capacity.inspect patch
  let counts := ((ready input).length,(ready patch).length)
  if before != none || after != some false || counts != (280,278) then
    throw (IO.userError s!"Unexpected verdict or pair count: {repr (before,after,counts)}")
  IO.println s!"Two-row consequence changed {repr before} to {repr after}; closed pair counts {counts.1} to {counts.2}"

#eval verify

end CanonicalResidual.WidePairSupport.OneRowAbsorption.Verdict
