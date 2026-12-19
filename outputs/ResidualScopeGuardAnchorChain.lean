import ResidualScopeGuardAnchorStarNative
import ResidualCommonPivotNative

/-! Binary implications restrict a list of signed anchor values to threshold phases. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorChain

open Cslib.Logic.PL
open ProjectionWidth.Unate (flip)

abbrev Lit := Literal Nat

def links (chain : Clause Nat) : CNF Nat := (chain.zip chain.tail).map fun (l,r) => [flip l,r]

def phase (chain : Clause Nat) (cut : Nat) : Clause Nat :=
  (chain.take cut).map flip ++ chain.drop cut

def cuts (chain : Clause Nat) : List Nat := List.range (chain.length + 1)

def Fits (pins : Clause Nat) (a : Nat → Bool) : Prop := ∀ l ∈ pins, l.eval a = true

theorem phase_length (chain : Clause Nat) (cut : Nat) : (phase chain cut).length = chain.length := by
  rw [phase,List.length_append,List.length_map,← List.length_append, List.take_append_drop]

theorem cuts_length (chain : Clause Nat) : (cuts chain).length = chain.length + 1 := by
  simp [cuts]

private theorem links_step (l r : Lit) (tail : Clause Nat) :
    links (l::r::tail) = [flip l,r] :: links (r::tail) := rfl

private theorem edge_eval (l r : Lit) (a : Nat → Bool) :
    Clause.eval a [flip l,r] = true ↔ (l.eval a = true → r.eval a = true) := by
  cases hl : l.eval a <;> simp [Clause.eval_cons,Clause.eval_nil,ProjectionWidth.Unate.eval_flip,hl]

private theorem phase_step (l : Lit) (tail : Clause Nat) (cut : Nat) :
    phase (l::tail) (cut+1) = flip l :: phase tail cut := rfl

private theorem all_after_true (l : Lit) (tail : Clause Nat) (a : Nat → Bool)
    (model : (links (l::tail)).eval a = true) (head : l.eval a = true) : Fits (l::tail) a := by
  induction tail generalizing l with
  | nil => simpa [Fits] using head
  | cons r tail ih =>
    rw [links_step,CNF.eval_cons,Bool.and_eq_true] at model
    have yes := (edge_eval l r a).mp model.1 head
    exact fun k used => (List.mem_cons.mp used).elim (fun eq => eq.symm ▸ head) (ih r model.2 yes k)

theorem retaining_phase (chain : Clause Nat) (a : Nat → Bool) (model : (links chain).eval a = true) :
    ∃ k ∈ cuts chain, Fits (phase chain k) a := by
  induction chain with
  | nil => exact ⟨0,by decide,by simp [Fits,phase]⟩
  | cons l tail ih =>
    by_cases head : l.eval a = true
    · refine ⟨0,List.mem_range.mpr (by simp),?_⟩
      simpa [phase] using all_after_true l tail a model head
    · have follows : (links tail).eval a = true := by
        cases tail with
        | nil => rfl
        | cons r rest =>
          rw [links_step,CNF.eval_cons,Bool.and_eq_true] at model
          exact model.2
      obtain ⟨k,hk,fit⟩ := ih follows
      refine ⟨k+1,?_ ,?_⟩
      · have bound := List.mem_range.mp (show k ∈ List.range (tail.length+1) from hk)
        exact List.mem_range.mpr (by simp only [List.length_cons]; omega)
      · rw [phase_step]
        intro r hr
        rcases List.mem_cons.mp hr with rfl | prior
        · rw [ProjectionWidth.Unate.eval_flip,Bool.eq_false_iff.mpr head,Bool.not_false]
        · exact fit r prior

theorem phase_links (chain : Clause Nat) (a : Nat → Bool) (k : Nat) (fit : Fits (phase chain k) a) :
    (links chain).eval a = true := by
  induction chain generalizing k with
  | nil => rfl
  | cons l tail ih =>
    cases tail with
    | nil => rfl
    | cons r tail =>
      rw [links_step,CNF.eval_cons,Bool.and_eq_true]
      cases k with
      | zero =>
        have fs : Fits (l::r::tail) a := by simpa [phase] using fit
        refine ⟨(edge_eval ..).mpr (fun _ => fs r (by simp)),ih 0 ?_⟩
        change Fits (r::tail) a
        exact fun w hw => fs w (List.mem_cons_of_mem _ hw)
      | succ k =>
        rw [phase_step] at fit
        have no : l.eval a ≠ true := by
          intro yes
          have value := fit (flip l) List.mem_cons_self
          rw [ProjectionWidth.Unate.eval_flip,yes] at value
          contradiction
        exact ⟨(edge_eval ..).mpr (fun yes => (no yes).elim),ih k (fun w hw => fit w (List.mem_cons_of_mem _ hw))⟩

theorem exact_phases (chain : Clause Nat) (a : Nat → Bool) :
    (links chain).eval a = true ↔ ∃ k ∈ cuts chain, Fits (phase chain k) a :=
  ⟨retaining_phase chain a,fun ⟨k,_,h⟩ => phase_links chain a k h⟩

theorem phase_recovers_cut (chain : Clause Nat) (a : Nat → Bool) (k : Nat)
    (listed : k ∈ cuts chain) (fit : Fits (phase chain k) a) :
    (chain.map (fun l => l.eval a)).count false = k := by
  have size : k ≤ chain.length := Nat.le_of_lt_succ (List.mem_range.mp listed)
  clear listed
  induction chain generalizing k with
  | nil =>
    have zero : k = 0 := Nat.eq_zero_of_le_zero size
    simp [zero]
  | cons l ls ih =>
    cases k with
    | zero =>
      apply List.count_eq_zero.mpr
      intro found
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp found
      have good := fit r (show r ∈ phase (l::ls) 0 from hr)
      exact Bool.false_ne_true (eq.symm.trans good)
    | succ k =>
      rw [phase_step] at fit
      have z : l.eval a = false := by
        have yes := fit (flip l) List.mem_cons_self
        rwa [ProjectionWidth.Unate.eval_flip,Bool.not_eq_true'] at yes
      have tail := ih k (fun r hr => fit r (List.mem_cons_of_mem _ hr)) (Nat.le_of_succ_le_succ size)
      simp [z,tail]

theorem unique_phase {chain : Clause Nat} {a : Nat → Bool} {k j : Nat}
    (hk : k ∈ cuts chain) (hj : j ∈ cuts chain)
    (fitK : Fits (phase chain k) a) (fitJ : Fits (phase chain j) a) : k = j :=
  (phase_recovers_cut chain a k hk fitK).symm.trans (phase_recovers_cut chain a j hj fitJ)

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorChain
