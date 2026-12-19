import ResidualAffineCoverProjectedLinearRefutation
import ResidualAffineCoverGuardScopePairSharedBarrier

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.LinearWitness

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open AffineCoverTwoCuts (Answer scan directions probe independent stage after probe_unshared join_false
  independent_exact fallback ask cell)
open AffineCoverGuard.Restriction (rank encoded_rank_three findUnion findUnion_exact
  encoded_rank_two_guard_open)
open AffineRelativeBasis (select_length)
open DistinctSupports (support_mem)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family
  (shift shift_good make)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding
  (relabel_linear)

set_option maxRecDepth 15500
set_option maxHeartbeats 1900000

private abbrev familyEncode :=
  CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode

theorem shared_linear_subfamily {f : CNF Nat} (linear : HornPair.LinearThree f) :
    (AffineCoverGuard.Restriction.ScopePair.Shared.compile (shift f)).2 ⊆ familyEncode f := by
  have shape := CoveredPivot.Linear.exact_three linear
  have relabeled : HornPair.LinearThree (shift f) :=
    relabel_linear linear (name := (· + 1)) (fun _ _ same => Nat.add_right_cancel same)
  have nz : AffineCoverGuard.Linear.Nonzero (shift f) := by
    intro c hc zero
    obtain ⟨l,used,eq⟩ := support_mem.mp zero
    have marked := List.all_eq_true.mp ((shift_good shape).2 c hc) l used
    simp [eq] at marked
  have no := AffineCoverGuard.Restriction.ScopePair.pick_linear_none relabeled nz
  have empty := (AffineCoverGuard.Restriction.ScopePair.Shared.hits_empty_iff _).mpr no
  intro d used
  change d ∈ (shift f).map make
  simpa [AffineCoverGuard.Restriction.ScopePair.Shared.compile,
    AffineCoverGuard.Restriction.ScopePair.Shared.assemble,
    AffineCoverGuard.Restriction.ScopePair.Shared.marked,empty] using used

private theorem thick_query_fixed (q : Query)
    (alive : ∀ d ∈ q.2,XORSAT.Satisfiable (d ++ q.1)) (thick : ∀ d ∈ q.2,3 ≤ rank q.1 d) :
    AffineCoverGrouped.Saturation.close q = q := by
  have single : AffineCoverClosure.pick q = none :=
    (AffineCoverClosure.no_pick q).mpr fun d used => ⟨alive d used,
      show 1 < rank q.1 d from (by omega : 1 < (3 : Nat)).trans_le (thick d used)⟩
  have pairs : AffineCoverPairClosure.pickPair q = none := (AffineCoverPairClosure.no_pair q).mpr (by
    intro c seen d _
    cases eval : findUnion (q.1,(c,d)) with
    | none => rfl
    | some e =>
      have two : rank q.1 c = 2 := (findUnion_exact eval).1.2.2.1
      have atLeast := thick c seen
      omega)
  have noOffer : AffineCoverGrouped.Saturation.offer q = none :=
    (AffineCoverGrouped.Saturation.offer_none q).mpr (by
      intro e proper cover
      obtain ⟨a,on⟩ := proper.1
      obtain ⟨isE,isBase⟩ := (AffineCoverGrouped.side_exact q.1 e a).mp on
      obtain ⟨d,hd,_,two,_,_⟩ := cover a isBase isE
      have atLeast := thick d hd
      omega)
  have idle : AffineCoverGrouped.Saturation.step q = q := by
    simp [AffineCoverGrouped.Saturation.step,AffineCoverGrouped.Saturation.ordinary,single,pairs,noOffer]
  exact Function.iterate_fixed idle _

private theorem scan_no_false_of_local {q : Query}
    (leaves : ∀ e f : Eqn,XORSAT.Satisfiable (cell q e f).1 → ask (cell q e f) ≠ some false) :
    scan q ≠ some false := by
  intro hit
  obtain ⟨e,_,first⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨f,_,answer⟩ := List.exists_of_findSome?_eq_some first
  have answer : probe q e f = some false := answer
  by_cases yes : independent (stage q e) f = true
  · rw [probe_unshared _ _ _ yes] at answer
    have bad : ask (cell q e f) = some false := ((join_false ..).mp ((join_false ..).mp answer).1).1
    exact leaves e f ((independent_exact _ _ _).mp yes).1 bad
  · simp [probe,after,yes] at answer

theorem direct_linear_never_refutes {f : CNF Nat} (linear : HornPair.LinearThree f) :
    Iteration.runCNF f ≠ some false := by
  intro hit
  unfold Iteration.runCNF at hit
  split at hit
  · let q := AffineCoverGuard.Restriction.ScopePair.Shared.compile (shift f)
    change Iteration.run q = some false at hit
    have subset : q.2 ⊆ familyEncode f := shared_linear_subfamily linear
    have shape := CoveredPivot.Linear.exact_three linear
    have thick (d : Equations) (used : d ∈ q.2) : 3 ≤ rank q.1 d :=
      (encoded_rank_three shape (subset used)).ge
    have alive (d : Equations) (used : d ∈ q.2) : XORSAT.Satisfiable (d ++ q.1) :=
      ((AffineCoverClosure.no_pick _).mp (AffineCoverPairClosure.encoded_stopped shape).1 d (subset used)).1
    have rootFixed := thick_query_fixed q alive thick
    have safe (e g : Eqn) (live : XORSAT.Satisfiable (cell q e g).1) : ask (cell q e g) ≠ some false := by
      intro bad
      have limit : rank [] [g,e] ≤ 2 := select_length _ _
      have transferred : ask ([g,e],familyEncode f) = some false :=
        ask_refutation_monotone (large := cell q e g) (small := ([g,e],familyEncode f))
          (fun _ h => h) subset bad
      exact AffineCoverTwoCuts.linear_live_rank_two_cell_cannot_refute linear limit live transferred
    have noScan := scan_no_false_of_local safe
    have solveBase : XORSAT.solve q.1 = true := by
      change XORSAT.solve [] = true
      decide +kernel
    have noFall : fallback q ≠ some false := by
      intro early
      cases blank : q.2.isEmpty with
      | false => exact noScan (by simpa [fallback,AffineCoverPairClosure.finish,blank] using early)
      | true => simp [fallback,AffineCoverPairClosure.finish,blank,solveBase] at early
    have noLearns : learn q = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro d seen
      obtain ⟨e,_,g,_,good,_⟩ := learned_exact.mp seen
      exact safe e g good.1 good.2.2
    have defs : (finish q).1.1.1 = q :=
      congrArg (fun p : Frame => p.1.1) (rounds_shape (seed q) _ (List.nil_sublist _)).1
    have noDiff : premise (finish q) = q := by
      unfold premise
      rw [defs,no_first_learning_stays_empty noLearns,List.append_nil]
    rw [Iteration.run,rootFixed,runFrom] at hit
    cases prior : fallback q with
    | some bit =>
      have equal : some bit = some false := by simpa [prior] using hit
      exact noFall (prior.trans equal)
    | none =>
      have result : AffineCoverPairClosure.finish q = some false := by
        simpa only [prior,noDiff,AffineCoverGrouped.Saturation.run,rootFixed] using hit
      cases blank : q.2.isEmpty <;> simp [AffineCoverPairClosure.finish,blank,solveBase] at result
  · contradiction

theorem direct_route_abstains : Iteration.runCNF input = none := by
  cases h : Iteration.runCNF input with
  | none => rfl
  | some b =>
    cases b with
    | false => exact (direct_linear_never_refutes input_linear h).elim
    | true => exact (linear_fixture_unsatisfiable ((Iteration.runCNF_exact h).mp rfl)).elim

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.LinearWitness

