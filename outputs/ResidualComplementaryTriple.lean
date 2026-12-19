import ResidualTransversalThreePorts

/-! Projection through a private complementary triple has either no constraint or one clause. -/
namespace CanonicalResidual.ComplementaryTriple

open Cslib.Logic.PL

abbrev Phase := Bool × Bool × Bool
abbrev Inner := Literal Nat × Literal Nat

def phases : List Phase :=
  [(false,false,true),(false,true,false),(false,true,true),(true,false,false),(true,false,true),(true,true,false)]

def atPhase (s : Phase) (i : Nat) : Bool := if i = 0 then s.1 else if i = 1 then s.2.1 else s.2.2

def valid (p : Inner) : Prop := p.1.1 < 3 ∧ p.2.1 < 3 ∧ p.1.1 ≠ p.2.1

def pass (s : Phase) (p : Inner) : Bool := (atPhase s p.1.1 == p.1.2) || (atPhase s p.2.1 == p.2.2)

def denied (p : Inner) : Finset Phase := phases.toFinset.filter fun s => pass s p = false

theorem phase_mem (a b c : Bool) : (a,b,c) ∈ phases ↔ (a || b || c) = true ∧ (!a || !b || !c) = true := by
  cases a <;> cases b <;> cases c <;> decide

private theorem three_cases {v : Nat} (h : v < 3) : v = 0 ∨ v = 1 ∨ v = 2 := by omega

theorem denied_card (p : Inner) (h : valid p) : (denied p).card ≤ 2 := by
  obtain ⟨⟨i,a⟩,⟨j,b⟩⟩ := p
  obtain ⟨hi,hj,hneq⟩ := h
  rcases three_cases hi with rfl | rfl | rfl <;> rcases three_cases hj with rfl | rfl | rfl
  all_goals first | contradiction | cases a <;> cases b <;> decide

theorem equal_sign_denies_one (p : Inner) (h : valid p) (same : p.1.2 = p.2.2) : (denied p).card = 1 := by
  obtain ⟨⟨i,a⟩,⟨j,b⟩⟩ := p
  obtain ⟨hi,hj,hneq⟩ := h
  change a = b at same
  subst b
  rcases three_cases hi with rfl | rfl | rfl <;> rcases three_cases hj with rfl | rfl | rfl
  all_goals first | contradiction | cases a <;> decide

theorem passes_two (p q : Inner) (hp : valid p) (hq : valid q) :
    ∃ s ∈ phases, pass s p = true ∧ pass s q = true := by
  classical
  by_contra no
  have cover : phases.toFinset ⊆ denied p ∪ denied q := by
    intro s within
    have seen := List.mem_toFinset.mp within
    cases a : pass s p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨within,a⟩)
    · cases b : pass s q
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨within,b⟩)
      · exact (no ⟨s,seen,a,b⟩).elim
  have six : phases.toFinset.card = 6 := by decide
  have less := Finset.card_le_card cover
  have union := Finset.card_union_le (denied p) (denied q)
  have a := denied_card p hp
  have b := denied_card q hq
  omega

def extension (p q r : Inner) (a b c : Bool) : Bool :=
  phases.any fun s => (a || pass s p) && (b || pass s q) && (c || pass s r)

theorem extension_spec {p q r : Inner} {a b c : Bool} : extension p q r a b c = true ↔
    ∃ s ∈ phases, (a || pass s p) = true ∧ (b || pass s q) = true ∧ (c || pass s r) = true := by
  simp [extension,and_assoc]

theorem extension_exact (p q r : Inner) (hp : valid p) (hq : valid q) (hr : valid r) (a b c : Bool) :
    extension p q r a b c = (extension p q r false false false || a || b || c) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro on
    by_cases any : (a || b || c) = true
    · cases h : extension p q r false false false
      · simpa [h] using any
      · simp
    · have zeros : a = false ∧ b = false ∧ c = false := by
        cases a <;> cases b <;> cases c <;> simp_all
      simpa [zeros.1,zeros.2.1,zeros.2.2] using on
  · intro on
    simp only [Bool.or_eq_true] at on
    rcases on with ((already | ha) | hb) | hc
    · obtain ⟨s,seen,yes₁,yes₂,yes₃⟩ := extension_spec.mp already
      have holds (x y : Bool) (h : (false || y) = true) : (x || y) = true := by simp_all
      exact extension_spec.mpr ⟨s,seen,holds a _ yes₁,holds b _ yes₂,holds c _ yes₃⟩
    · obtain ⟨s,seen,yes₂,yes₃⟩ := passes_two q r hq hr
      exact extension_spec.mpr ⟨s,seen,by simp [ha],by simp [yes₂],by simp [yes₃]⟩
    · obtain ⟨s,seen,yes₁,yes₃⟩ := passes_two p r hp hr
      exact extension_spec.mpr ⟨s,seen,by simp [yes₁],by simp [hb],by simp [yes₃]⟩
    · obtain ⟨s,seen,yes₁,yes₂⟩ := passes_two p q hp hq
      exact extension_spec.mpr ⟨s,seen,by simp [yes₁],by simp [yes₂],by simp [hc]⟩

theorem failure_requires_full_denials {p q r : Inner} (hp : valid p) (hq : valid q) (hr : valid r)
    (fail : extension p q r false false false = false) :
    (denied p).card = 2 ∧ (denied q).card = 2 ∧ (denied r).card = 2 := by
  classical
  have cover : phases.toFinset ⊆ (denied p ∪ denied q) ∪ denied r := by
    intro s phase
    cases a : pass s p
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨phase,a⟩))
    · cases b : pass s q
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨phase,b⟩))
      · cases c : pass s r
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨phase,c⟩)
        · have yes : extension p q r false false false = true := extension_spec.mpr
              ⟨s,List.mem_toFinset.mp phase,by simp [a],by simp [b],by simp [c]⟩
          simp [fail] at yes
  have six : phases.toFinset.card = 6 := by decide
  have low := Finset.card_le_card cover
  have u := Finset.card_union_le (denied p) (denied q)
  have v := Finset.card_union_le (denied p ∪ denied q) (denied r)
  have a := denied_card p hp
  have b := denied_card q hq
  have c := denied_card r hr
  omega

def cycle : Inner × Inner × Inner := (((0,false),(1,true)),((1,false),(2,true)),((2,false),(0,true)))

def brokenCycle : Inner × Inner × Inner := (((0,false),(1,true)),((1,false),(2,true)),((2,true),(0,true)))

theorem cycle_requires_boundary : extension cycle.1 cycle.2.1 cycle.2.2 false false false = false := by decide

theorem brokenCycle_erases : extension brokenCycle.1 brokenCycle.2.1 brokenCycle.2.2 false false false = true := by decide

end CanonicalResidual.ComplementaryTriple

#print axioms CanonicalResidual.ComplementaryTriple.extension_exact
#print axioms CanonicalResidual.ComplementaryTriple.failure_requires_full_denials
