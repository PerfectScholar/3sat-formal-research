import ResidualTernaryControlBoundaryWideEntry

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Wide

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)

def FullOutside (bs : List Block) : Prop :=
  ∀ b ∈ bs, ∀ a : Assignment, ∃ t : Assignment, Model b t ∧
    ∀ v ∈ bankNames (bs.filter (· != b)), t v = a v

theorem fullOutside_mono {xs ys : List Block} (sub : xs.Sublist ys) (full : FullOutside ys) : FullOutside xs := by
  intro b hb a
  obtain ⟨t,yes,pins⟩ := full b (sub.subset hb) a
  exact ⟨t,yes,fun _ h => pins _ (((sub.filter _).flatMap names).subset h)⟩

theorem full_projection {s : State} (taut : ∀ a : Assignment, s.1.eval a = true)
    (full : FullOutside s.2) {b : Block} (hb : b ∈ s.2) (a : Assignment) : Projection (layout s b).1 a := by
  obtain ⟨t,yes,pins⟩ := full b hb a
  have inner : (layout s b).1.1.1.eval t = true := (CNF.eval_eq_true_iff ..).mpr
    (fun r hr => (CNF.eval_eq_true_iff ..).mp (taut t) r (List.mem_filter.mp hr).1)
  exact ⟨t,inner,yes,fun v hv => pins v ((layout_shared s b).mp hv).2⟩

theorem full_offer {s : State} (valid : CheckedInput s) (taut : ∀ a : Assignment, s.1.eval a = true)
    (full : FullOutside s.2) {b : Block} (hb : b ∈ s.2) : (offer s b).isSome = true := by
  obtain ⟨lo,hi⟩ := valid.2 b hb
  have inner : Binary (layout s b).1.1.1 := fun r hr => valid.1 r (List.mem_filter.mp hr).1
  have empty : Binary ([] : CNF Nat) := by simp [Binary]
  have pass := (inspect_iff_binary inner lo hi).mpr ⟨[],empty,fun a =>
    ⟨fun _ => full_projection taut full hb a,fun _ => rfl⟩⟩
  cases h : inspect (layout s b).1 <;> simp [h,offer] at pass ⊢

theorem full_step {s : State} (valid : CheckedInput s) (taut : ∀ a : Assignment, s.1.eval a = true)
    (full : FullOutside s.2) : (∀ a : Assignment, (step s).1.eval a = true) ∧ FullOutside (step s).2 := by
  rcases step_cases s with ⟨_,same⟩ | ⟨b,hb,pass,next⟩
  · rw [same]
    exact ⟨taut,full⟩
  · rw [next]
    refine ⟨?_,fullOutside_mono List.filter_sublist full⟩
    intro a
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have used : r ∈ (layout s b).2.1 ++ message (layout s b).1 := List.mem_dedup.mp hr
    rcases List.mem_append.mp used with old | learned
    · exact (CNF.eval_eq_true_iff ..).mp (taut a) r (List.mem_filter.mp old).1
    · have inner : Binary (layout s b).1.1.1 := fun c hc => valid.1 c (List.mem_filter.mp hc).1
      obtain ⟨lo,hi⟩ := valid.2 b hb
      have yes := (inspect_exact inner lo hi pass a).mpr (full_projection taut full hb a)
      exact (CNF.eval_eq_true_iff ..).mp yes r learned

theorem full_close_empty {s : State} (valid : CheckedInput s) (taut : ∀ a : Assignment, s.1.eval a = true)
    (full : FullOutside s.2) : (close s).2 = [] := by
  have clear (n : Nat) (q : State) (checked : CheckedInput q) (all : ∀ a : Assignment, q.1.eval a = true)
      (can : FullOutside q.2) (fuel : q.2.length ≤ n) : (step^[n] q).2 = [] := by
    induction n generalizing q with
    | zero => exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fuel)
    | succ n ih =>
      by_cases none' : pick q = none
      · have empty : q.2 = [] := by
          cases rows : q.2 with
          | nil => rfl
          | cons b bs =>
            have hb : b ∈ q.2 := by rw [rows]; simp
            have no := List.findSome?_eq_none_iff.mp none' b hb
            have yes := full_offer checked all can hb
            simp [no] at yes
        rw [Function.iterate_fixed (show step q = q by simp [step,none']),empty]
      · rw [Function.iterate_succ_apply]
        have ⟨nextTaut,nextFull⟩ := full_step checked all can
        exact ih _ (step_law q checked).1 nextTaut nextFull (by have := step_smaller none'; omega)
  have initial (a : Assignment) : (normalize s).1.eval a = true := (CNF.eval_eq_true_iff ..).mpr
    (fun r hr => (CNF.eval_eq_true_iff ..).mp (taut a) r (List.mem_dedup.mp hr))
  exact clear s.2.length (normalize s) (normalize_checked valid) initial full le_rfl

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Wide
