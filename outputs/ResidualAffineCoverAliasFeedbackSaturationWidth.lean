import ResidualAffineCoverAliasFeedbackTrialWidth

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Feedback

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.FeedbackWidth
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 9000
set_option maxHeartbeats 1200000

private def HasProofs (input : Fact Nat → Prop) (f : CNF Nat) : Prop :=
  ∀ r ∈ f,r.length ≤ 3 ∧ Proof input (clauseFact r)

private theorem learned_derivation {input : Fact Nat → Prop} {f : CNF Nat}
    (earlier : HasProofs input f) {r : Clause Nat} (hr : r ∈ learned f) :
    r.length ≤ 3 ∧ Proof input (clauseFact r) := by
  have width := Closure.learned_width hr
  obtain ⟨t,found,rfl⟩ := List.mem_map.mp hr
  exact ⟨width.le,trial_denial_width (q := query (f,t)) (by change 3 ≤ 3; decide)
    earlier (refuted_exact.mp found).2.2⟩

private theorem projected_derivation {input : Fact Nat → Prop} {f : CNF Nat}
    (earlier : HasProofs input f) {r : Clause Nat} (hr : r ∈ Projection.project f) :
    r.length ≤ 3 ∧ Proof input (clauseFact r) := by
  obtain ⟨p,rfl⟩ := Projection.project_rows hr
  obtain ⟨w,_,_,lo,hi⟩ := (Projection.project_exact f p).mp hr
  let left : Clause Nat := [p.1.negate,p.2.negate,(w,true)]
  let right : Clause Nat := [p.1.negate,p.2.negate,(w,false)]
  have zero : Proof input (clauseFact left) :=
    trial_denial_width (q := query (f,Projection.withPivot p w false)) (by change 3 ≤ 3; decide) earlier lo
  have one : Proof input (clauseFact right) :=
    trial_denial_width (q := query (f,Projection.withPivot p w true)) (by change 3 ≤ 3; decide) earlier hi
  have width : (Projection.denial p).length ≤ 3 := by change 2 ≤ 3; decide
  refine ⟨width,.infer [clauseFact left,clauseFact right] (by change 2 ≤ 4; decide)
    ((clause_width _).trans (width.trans (by decide))) ?_ ?_⟩
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact zero
    · exact one
  · intro a previous
    have lo : Clause.eval a left = true := previous (clauseFact left) List.mem_cons_self
    have hi : Clause.eval a right = true := previous (clauseFact right) (by simp)
    change Clause.eval a (Projection.denial p) = true
    cases bit : a w
    · simpa [left,Projection.denial,Clause.eval_cons,Literal.eval,bit] using lo
    · simpa [right,Projection.denial,Clause.eval_cons,Literal.eval,bit] using hi

private theorem feedback_preserves {input : Fact Nat → Prop} {f : CNF Nat} (earlier : HasProofs input f) :
    HasProofs input (advance f) := by
  intro r hr
  rcases List.mem_append.mp hr with old | new
  · exact earlier r old
  · exact ((mem_fresh.mp new).1).elim (learned_derivation earlier) (projected_derivation earlier)

private theorem feedback_close_preserves {input : Fact Nat → Prop} {f : CNF Nat}
    (earlier : HasProofs input f) : HasProofs input (close f) := by
  rw [close_iterate]
  generalize quota f = n
  induction n with
  | zero => exact earlier
  | succ n ih => rw [Function.iterate_succ_apply']; exact feedback_preserves ih

private theorem earlier_close_preserves {input : Fact Nat → Prop} {f : CNF Nat}
    (earlier : HasProofs input f) : HasProofs input (Closure.close f) := by
  rw [Closure.close_iterate]
  generalize Closure.quota f = n
  induction n with
  | zero => exact earlier
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro r hr
    rcases List.mem_append.mp hr with old | new
    · exact ih r old
    · exact learned_derivation ih (Closure.mem_fresh.mp new).1

private theorem reject_from_proofs {input : Fact Nat → Prop} {f : CNF Nat}
    (earlier : HasProofs input f) (hit : reject f = true) : Proof input (clauseFact []) := by
  let cut := SourceTorso.binaryRows (close f)
  have retained := feedback_close_preserves earlier
  have rows : ∀ r ∈ cut,r.length ≤ 2 := fun _ hr => (SourceTorso.mem_binary.mp hr).2
  have prior (r : Clause Nat) (hr : r ∈ cut) : Proof input (guarded [] (clauseFact r)) := by
    obtain ⟨narrow,proof⟩ := retained r (SourceTorso.mem_binary.mp hr).1
    exact weaken_with_guards (by decide) ((clause_width _).trans narrow) proof
  let p := clauseFact ([] : Clause Nat)
  have contradiction : Proof input (guarded [] p) := by
    refine binary_consequence (by decide) (by decide : p.scope.card ≤ 3) rows prior ?_
    intro a ma
    have yes := (TwoSAT.solve_eq_true_iff cut).mpr ⟨rows,a,ma⟩
    change (!TwoSAT.solve cut) = true at hit
    rw [yes] at hit
    contradiction
  refine .infer [guarded [] p] (by change 1 ≤ 4; decide) (by decide : p.scope.card ≤ 6) ?_ ?_
  · intro q hq
    obtain rfl : q = guarded [] p := by simpa using hq
    exact contradiction
  · intro a earlier
    exact earlier (guarded [] p) List.mem_cons_self (by simp [Agrees])

private theorem initial_proofs {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : HasProofs (ClauseInputs f) f :=
  fun r hr => ⟨width r hr,.input ⟨r,hr,rfl⟩ ((clause_width _).trans ((width r hr).trans (by decide)))⟩

theorem reject_has_bounded_proof {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (hit : reject f = true) :
    Derivation (ClauseInputs f) 4 6 (clauseFact []) :=
  reject_from_proofs (initial_proofs width) hit

theorem rejectAfterEarlierClose_has_bounded_proof {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (hit : rejectAfterEarlierClose f = true) : Derivation (ClauseInputs f) 4 6 (clauseFact []) :=
  reject_from_proofs (earlier_close_preserves (initial_proofs width)) hit

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Feedback
