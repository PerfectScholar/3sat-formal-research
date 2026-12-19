import ResidualAffinePhaseMaskCollectiveDenialSweep

/-! A single ordered sweep works for any sound, monotone local coverage test. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ThreeDenial.SafeSweep

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)

abbrev Test := Row → CNF Nat → Bool

def run (test : Test) (before : CNF Nat) : CNF Nat → CNF Nat
  | [] => []
  | c::tail => if test c (before ++ tail) then run test before tail else c :: run test (c::before) tail

theorem sublist (test : Test) (before todo : CNF Nat) : (run test before todo).Sublist todo := by
  induction todo generalizing before with
  | nil => exact .slnil
  | cons x xs ih => unfold run; split <;> first | exact (ih _).cons _ | exact (ih _).cons_cons _

theorem prior_run (F : AffineRows.Equations) (before todo : CNF Nat) :
    run (CollectiveDenial.remove F) before todo = CollectiveDenial.sweep F before todo := by
  induction todo generalizing before with
  | nil => rfl
  | cons c cs ih => simp only [run,CollectiveDenial.sweep,ih]

private theorem reorder (a : Assignment) (c : Row) (before rest : CNF Nat) :
    CNF.eval a (before ++ c::rest) = true ↔ CNF.eval a ((c::before) ++ rest) = true := by
  simp only [CNF.eval_eq_true_iff,List.forall_mem_append,List.forall_mem_cons]
  tauto

theorem exact_eval {named : Row → Prop} {test : Test} {before todo : CNF Nat} (a : Assignment)
    (sound : ∀ c (others : CNF Nat), (∀ r ∈ others, named r) → test c others = true →
      others.eval a = true → c.eval a = true)
    (scope : ∀ d ∈ before ++ todo, named d) :
    CNF.eval a (before ++ run test before todo) = true ↔ CNF.eval a (before ++ todo) = true := by
  induction todo generalizing before with
  | nil => rfl
  | cons c cs ih =>
    have rest (d : Row) (hd : d ∈ before ++ cs) : named d :=
      scope d (by simp only [List.mem_append,List.mem_cons] at hd ⊢; tauto)
    have appended (d : Row) (hd : d ∈ (c::before) ++ cs) : named d :=
      scope d (by simp only [List.mem_append,List.mem_cons] at hd ⊢; tauto)
    by_cases yes : test c (before ++ cs) = true
    · rw [run,ite_eq_left yes,ih rest]
      have law := sound c _ rest yes
      simp only [CNF.eval_eq_true_iff,List.forall_mem_append,List.forall_mem_cons] at law ⊢
      exact ⟨fun ⟨left,right⟩ => ⟨left,law ⟨left,right⟩,right⟩,fun ⟨left,_,right⟩ => ⟨left,right⟩⟩
    · rw [run,ite_eq_right yes,reorder,ih appended,← reorder]

theorem survivor {named : Row → Prop} {test : Test} {before todo pre : CNF Nat} {c : Row} {post : CNF Nat}
    (monotone : ∀ r (small large : CNF Nat), (∀ d ∈ large, named d) →
      small ⊆ large → test r small = true → test r large = true)
    (scope : ∀ d ∈ before ++ todo, named d) (splitAt : run test before todo = pre ++ c::post) :
    ¬ test c (before ++ pre ++ post) = true := by
  induction todo generalizing before pre c post with
  | nil =>
    have impossible : ([] : CNF Nat) = pre ++ c::post := splitAt
    cases pre <;> simp at impossible
  | cons r rs ih =>
    have rest (d : Row) (hd : d ∈ before ++ rs) : named d :=
      scope d (by simp only [List.mem_append,List.mem_cons] at hd ⊢; tauto)
    by_cases yes : test r (before ++ rs) = true
    · exact ih rest (by simpa [run,yes] using splitAt)
    · rw [run,ite_eq_right yes] at splitAt
      cases pre with
      | nil =>
        obtain ⟨same,tail⟩ := List.cons.inj splitAt
        subst c
        subst post
        intro covers
        apply yes
        apply monotone _ _ _ rest _ covers
        intro d hd
        rcases List.mem_append.mp hd with keep | suffix
        · simpa using List.mem_append_left rs keep
        · exact List.mem_append_right _ ((sublist test (r::before) rs).subset suffix)
      | cons d pre =>
        obtain ⟨same,tail⟩ := List.cons.inj splitAt
        subst d
        have updated (d : Row) (hd : d ∈ (r::before) ++ rs) : named d :=
          scope d (by simp only [List.mem_append,List.mem_cons] at hd ⊢; tauto)
        have later (d : Row) (hd : d ∈ (r::before) ++ pre ++ post) : named d := by
          apply updated d
          have kept : pre ++ c::post ⊆ rs := by
            intro z hz
            apply (sublist test (r::before) rs).subset
            rw [show run test (r::before) rs = pre ++ c::post from tail]
            exact hz
          simp only [List.mem_append] at hd ⊢
          rcases hd with (seen | seen) | seen
          · exact Or.inl seen
          · exact Or.inr (kept (List.mem_append_left _ seen))
          · exact Or.inr (kept (List.mem_append_right _ (List.mem_cons_of_mem _ seen)))
        exact fun covered => ih updated tail (monotone _ _ _ later
          (fun _ h => by simp only [List.mem_append,List.mem_cons] at h ⊢; tauto) covered)

theorem fixed {named : Row → Prop} {test : Test} {before todo : CNF Nat}
    (monotone : ∀ r (small large : CNF Nat), (∀ d ∈ large, named d) →
      small ⊆ large → test r small = true → test r large = true)
    (scope : ∀ d ∈ before ++ todo, named d)
    (blocked : ∀ pre c post, todo = pre ++ c::post → ¬ test c (before ++ pre ++ post) = true) :
    run test before todo = todo := by
  induction todo generalizing before with
  | nil => rfl
  | cons r rs ih =>
    have no : ¬ test r (before ++ rs) = true := fun yes => blocked [] r rs rfl (by simpa using yes)
    rw [run,ite_eq_right no]
    congr 1
    apply ih
    · intro d hd
      apply scope d
      simp only [List.mem_append,List.mem_cons] at hd ⊢
      tauto
    · intro pre c post eq found
      apply blocked (r::pre) c post (by simp [eq])
      apply monotone _ _ _ _ _ found
      · intro d hd
        apply scope d
        rw [eq]
        simp only [List.mem_append,List.mem_cons] at hd ⊢
        tauto
      · intro d hd
        simp only [List.mem_append,List.mem_cons] at hd ⊢
        tauto

abbrev State := CNF Nat × CNF Nat

def tick (test : Test) (s : State) (c : Row) : State :=
  let rest := s.2.drop 1
  (if test c (s.1 ++ rest) then s.1 else c::s.1,rest)

theorem fold_replays (test : Test) (before todo : CNF Nat) :
    todo.foldl (tick test) (before,todo) = ((run test before todo).reverse ++ before,[]) := by
  induction todo generalizing before with
  | nil => simp [run]
  | cons r rest ih =>
    by_cases verdict : test r (before ++ rest) = true
    · simp [tick,run,verdict,ih]
    · simp [tick,run,verdict,ih,List.reverse_cons,List.append_assoc]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ThreeDenial.SafeSweep
