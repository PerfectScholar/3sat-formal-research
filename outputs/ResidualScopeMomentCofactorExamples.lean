import ResidualScopeMomentCofactor

/-! Two width-two formulas with the same cofactor degrees and different parent degrees. -/
namespace CanonicalResidual.PinSummary.MomentCofactor.Examples

open Cslib.Logic.PL
open scoped BigOperators

def aligned : CNF (Option Bool) :=
  [[(none,true),(some false,true)],[(none,false),(some false,false)]]

def crossed : CNF (Option Bool) :=
  [[(none,true),(some false,true)],[(none,false),(some true,true)]]

def rejected (f : CNF (Option Bool)) : Set (Finset (Option Bool)) :=
  {s | f.eval (fun i => decide (i ∈ s)) = false}

def literalBad (i b : Bool) : Set (Finset Bool) := {s | decide (i ∈ s) ≠ b}

theorem aligned_sides :
    side (rejected aligned) false = literalBad false true ∧
      side (rejected aligned) true = literalBad false false := by
  constructor <;> ext s <;>
    simp [side,rejected,aligned,literalBad,withBit,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem crossed_sides :
    side (rejected crossed) false = literalBad false true ∧
      side (rejected crossed) true = literalBad true true := by
  constructor <;> ext s <;>
    simp [side,rejected,crossed,literalBad,withBit,CNF.eval_cons,Clause.eval_cons,Literal.eval]

private def literal (i b : Bool) : Polynomial Bool :=
  fun t => (if t = {i} then 1 else 0) + (if t = ∅ then if b then 0 else 1 else 0)

private theorem literal_small (i b : Bool) : DegreeLE 1 (literal i b) := by
  intro t high
  have empty : t ≠ ∅ := by intro h; simp [h] at high
  have single : t ≠ {i} := by intro h; simp [h] at high
  simp [literal,empty,single]

private theorem literal_value (i b : Bool) (s : Finset Bool) :
    eval (literal i b) s = if decide (i ∈ s) = b then 1 else 0 := by
  by_cases h : i ∈ s <;> cases b <;>
    simp [eval,literal,Finset.sum_add_distrib,Finset.mem_powerset,h]
  decide

private theorem literal_vanishes (i b : Bool) : Vanishes (literalBad i b) (literal i b) := by
  intro s bad
  exact (literal_value i b s).trans (ite_eq_right bad)

private theorem literal_hit (i b : Bool) : ∃ s, eval (literal i b) s ≠ 0 := by
  refine ⟨if b then {i} else ∅,?_⟩
  rw [literal_value]
  cases b <;> simp

theorem literal_minimum (i b : Bool) : Minimum 1 (literalBad i b) := by
  refine ⟨⟨literal i b,literal_small i b,literal_vanishes i b,literal_hit i b⟩,?_⟩
  intro d hd
  obtain rfl : d = 0 := by omega
  apply no_degree_zero
  cases b
  · exact ⟨{i},by simp [literalBad]⟩
  · exact ⟨∅,by simp [literalBad]⟩

private theorem parent_zero_from_false {bad : Set (Finset (Option Bool))}
    (h : side bad false = literalBad false true) : ¬ HasCertificate 0 bad := by
  apply no_degree_zero
  refine ⟨withBit false ∅,?_⟩
  show ∅ ∈ side bad false
  simp [h,literalBad]

theorem aligned_minimum : Minimum 1 (rejected aligned) := by
  constructor
  · apply (cofactor_criterion 1 _).mpr
    rw [aligned_sides.1,aligned_sides.2]
    refine ⟨literal false true,literal false false,literal_small false true,literal_small false false,?_,
      literal_vanishes false true,literal_vanishes false false,Or.inl (literal_hit false true)⟩
    intro t high
    have empty : t ≠ ∅ := by intro h; simp [h] at high
    simp [literal,empty]
  · intro d hd
    obtain rfl : d = 0 := by omega
    exact parent_zero_from_false aligned_sides.1

private theorem degree_one_zero {p : Polynomial Bool} (small : DegreeLE 1 p)
    (constant : p ∅ = 0) (left : p {false} = 0) (right : p {true} = 0) : p = 0 := by
  funext t
  by_cases empty : t = ∅
  · exact empty ▸ constant
  · by_cases big : 1 < t.card
    · exact small t big
    · have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
      cases i
      · exact left
      · exact right

theorem crossed_no_linear : ¬ HasCertificate 1 (rejected crossed) := by
  intro has
  obtain ⟨p,q,lp,lq,agree,zp,zq,hit⟩ := (cofactor_criterion 1 _).mp has
  rw [crossed_sides.1] at zp
  rw [crossed_sides.2] at zq
  have p0 : p ∅ = 0 := by simpa [eval] using zp ∅ (by simp [literalBad])
  have q0 : q ∅ = 0 := by simpa [eval] using zq ∅ (by simp [literalBad])
  have singletonPowerset (i : Bool) : ({i} : Finset Bool).powerset = {∅,{i}} := by
    ext s
    simp [Finset.subset_singleton_iff]
  have p1 : p {true} = 0 := by
    simpa [eval,singletonPowerset,p0] using zp {true} (by simp [literalBad])
  have q1 : q {false} = 0 := by
    simpa [eval,singletonPowerset,q0] using zq {false} (by simp [literalBad])
  have pzero := degree_one_zero lp p0 ((agree {false} (by simp)).trans q1) p1
  have qzero := degree_one_zero lq q0 q1 ((agree {true} (by simp)).symm.trans p1)
  rcases hit with ⟨s,hit⟩ | ⟨s,hit⟩
  · simp [pzero,eval] at hit
  · simp [qzero,eval] at hit

theorem crossed_minimum : Minimum 2 (rejected crossed) := by
  constructor
  · apply child_implies_parent_succ
    exact Or.inl (crossed_sides.1 ▸ (literal_minimum false true).1)
  · intro d hd
    have low : d = 0 ∨ d = 1 := by omega
    rcases low with rfl | rfl
    · exact parent_zero_from_false crossed_sides.1
    · exact crossed_no_linear

end CanonicalResidual.PinSummary.MomentCofactor.Examples
