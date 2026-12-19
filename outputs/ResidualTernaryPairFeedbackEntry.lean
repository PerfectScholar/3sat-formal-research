import ResidualTernaryPairFeedback

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback.Pairwise

open Cslib.Logic.PL Cslib.Complexity
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize_exact)

def residual (s : State) : State :=
  let f := train s
  (f,s.2.filter fun b => !(covered f b))

theorem residual_exact (s : State) (valid : CheckedInput s) (a : Assignment) :
    Holds (residual s) a ↔ Holds s a := by
  rw [← train_holds s valid a]
  constructor
  · rintro ⟨base,all⟩
    refine ⟨base,fun b hb => ?_⟩
    by_cases ok : covered (train s) b = true
    · exact (covered_exact (train_binary s) b).mp ok a base
    · exact all b (List.mem_filter.mpr ⟨hb,by simp [ok]⟩)
  · rintro ⟨base,all⟩
    exact ⟨base,fun b hb => all b (List.mem_filter.mp hb).1⟩

theorem residual_checked {s : State} (valid : CheckedInput s) : CheckedInput (residual s) :=
  ⟨train_binary s,fun b hb => valid.2 b (List.mem_filter.mp hb).1⟩

theorem includes_single {s : State} (valid : CheckedInput s) : Feedback.train s ⊆ train s := by
  apply Feedback.train_least valid (train_binary s) (train_includes s valid.1)
  intro r hr
  obtain ⟨listed,yes⟩ := List.mem_filter.mp hr
  rcases Bool.or_eq_true_iff.mp yes with old | learned
  · exact List.contains_iff_mem.mp old
  · obtain ⟨b,hb,checks⟩ := List.any_eq_true.mp learned
    obtain ⟨bl,br⟩ := valid.2 b hb
    exact train_consequence valid hb hb listed
      (fun a frame model _ => (common_exact (train_binary s) bl br r).mp checks a frame model)

theorem residual_sublist {s : State} (valid : CheckedInput s) :
    (residual s).2.Sublist (Feedback.residual s).2 := by
  apply List.sublist_filter_iff.mpr
  refine ⟨(residual s).2,List.filter_sublist,(List.filter_eq_self.mpr ?_).symm⟩
  intro b hb
  by_cases old : covered (Feedback.train s) b = true
  · have oldSem := (covered_exact (Feedback.train_binary s) b).mp old
    have now := (covered_exact (train_binary s) b).mpr fun a ha =>
      oldSem a ((CNF.eval_eq_true_iff ..).mpr fun r hr =>
        (CNF.eval_eq_true_iff ..).mp ha r (includes_single valid hr))
    have bad := (List.mem_filter.mp hb).2
    change !(covered (train s) b) = true at bad
    simp [now] at bad
  · simp [old]

theorem pair_extends {s : State} (valid : CheckedInput s)
    (live : (train s).Satisfiable) {b c : Block} (hb : b ∈ s.2) (hc : c ∈ s.2) :
    ∃ a : Assignment, (train s).eval a = true ∧ Model b a ∧ Model c a := by
  by_contra missing
  have zero : ([] : Clause Nat) ∈ train s :=
    train_consequence valid hb hc (catalog_mem.mpr (by simp))
      (fun a hf h₁ h₂ => (missing ⟨a,hf,h₁,h₂⟩).elim)
  obtain ⟨a,h⟩ := live
  have model := (CNF.eval_eq_true_iff ..).mp h [] zero
  simp at model

theorem small_binary_core {s : State} (valid : CheckedInput s) (few : (residual s).2.length ≤ 2) :
    TwoSAT.solve (train s) = true ↔ ∃ a, Holds s a := by
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right (train_binary s)]
  constructor
  · intro live
    have choose (bs : List Block) (small : bs.length ≤ 2) (sub : bs ⊆ s.2) :
        ∃ a, Holds (train s,bs) a := by
      rcases bs with _ | ⟨b,_ | ⟨c,rest⟩⟩
      · obtain ⟨a,base⟩ := live
        exact ⟨a,base,by simp⟩
      · have used := sub (List.mem_cons_self : b ∈ [b])
        obtain ⟨a,base,first,_⟩ := pair_extends valid live used used
        exact ⟨a,base,by simpa only [List.forall_mem_singleton] using first⟩
      · have empty : rest = [] := by simpa using small
        subst rest
        have hb : b ∈ s.2 := sub (by simp)
        have hc : c ∈ s.2 := sub (by simp)
        obtain ⟨a,base,first,second⟩ := pair_extends valid live hb hc
        refine ⟨a,base,?_⟩
        intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl
        · exact first
        · exact second
    have sub : (residual s).2 ⊆ s.2 := (List.filter_sublist : (residual s).2.Sublist s.2).subset
    obtain ⟨a,yes⟩ := choose (residual s).2 few sub
    exact ⟨a,(residual_exact s valid a).mp yes⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,((train_holds s valid a).mpr yes).1⟩

def finishPair (k : Nat) (s : State) : Option Bool :=
  let q := residual s
  if q.2.length ≤ 2 then some (TwoSAT.solve q.1) else finish k q

theorem finishPair_exact (k : Nat) {s : State} (valid : CheckedInput s)
    {b : Bool} (found : finishPair k s = some b) : b = true ↔ ∃ a, Holds s a := by
  by_cases few : (residual s).2.length ≤ 2
  · rw [finishPair,ite_eq_left few] at found
    rw [← Option.some.inj found]
    exact small_binary_core valid few
  · rw [finishPair,ite_eq_right few] at found
    exact (finish_exact k (residual_checked valid) found).trans (exists_congr fun a => residual_exact s valid a)

def attempt (k : Nat) (f : CNF Nat) : Option Bool := finishPair k (prepare f)

theorem attempt_exact (k : Nat) (f : CNF Nat) {b : Bool} (found : attempt k f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (finishPair_exact k (load_checked _) found).trans
    ((exists_congr (prepare_exact f)).trans (legalize_exact f))

def decideCNF (k : Nat) (f : CNF Nat) : Option Bool :=
  (attempt k f).orElse fun _ => Feedback.decideCNF k f

theorem decideCNF_exact (k : Nat) (f : CNF Nat) {b : Bool} (found : decideCNF k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : attempt k f with
  | none => exact Feedback.decideCNF_exact k f (by simpa [decideCNF,h] using found)
  | some c =>
    have eq : c = b := by simpa [decideCNF,h] using found
    subst c
    exact attempt_exact k f h

theorem decideCNF_retains (k : Nat) (f : CNF Nat) {b : Bool} (found : Feedback.decideCNF k f = some b) :
    decideCNF k f = some b := by
  cases h : attempt k f with
  | none => simpa [decideCNF,h] using found
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((attempt_exact k f h).trans (Feedback.decideCNF_exact k f found).symm)
    simp [decideCNF,h,eq]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback.Pairwise
