import ResidualConditionalPairAffineHull

namespace CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.AffineHull

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 9000
set_option maxHeartbeats 2550000

private theorem consumed_rows {q : Query} {r : Clause Nat} (used : r ∈ q.2)
    {a : Assignment} (i : Nat) (board : ((RankOneClosure.step)^[i] q).1.Holds a)
    (removed : r ∉ ((RankOneClosure.step)^[i] q).2) : r.eval a = true := by
  induction i with
  | zero => exact (removed used).elim
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at board removed
    by_cases h : r ∈ ((RankOneClosure.step)^[i] q).2
    · exact RankOneClosure.step_removed board h removed
    · exact ih (RankOneClosure.step_board board) h

theorem rankOne_final_row {q : Query} {r : Clause Nat} (used : r ∈ q.2)
    (rankOne : RankOneClosure.Local (RankOneClosure.close q).1 r)
    {a : Assignment} (board : (RankOneClosure.close q).1.Holds a) : r.eval a = true := by
  apply consumed_rows used q.2.length board
  intro still
  have absent := (RankOneClosure.no_change_iff _).mp (RankOneClosure.close_fixed q) r still
  have found := RankOneClosure.inspect_complete rankOne
  rw [absent] at found
  contradiction

theorem augment_retains_or_entails {q : Query} {r : Clause Nat} (used : r ∈ q.2) :
    r ∈ (augment q).2 ∨ ∀ a : Assignment,(augment q).1.Holds a → r.eval a = true := by
  by_cases h : r ∈ clauses (OppositeBinaryBalance.close (collect q.2))
  · apply Or.inr
    intro a board
    have parity := ((holds_append ..).mp board).1
    have model := (parity_exact (close_closed (collect q.2)) a).mp parity
    exact (CNF.eval_eq_true_iff ..).mp model r h
  · exact Or.inl (List.mem_filter.mpr ⟨used,by simp [h]⟩)

theorem phaseImpossible_of_relay_fan {q : Query} {uv : Edge} {b c : Bool} {w p : Nat}
    (pin : [(w,true)] ∈ (slice (slice q uv.1 b) uv.2 c).2)
    (yes : [(w,false),(p,true)] ∈ (slice (slice q uv.1 b) uv.2 c).2)
    (no : [(w,false),(p,false)] ∈ (slice (slice q uv.1 b) uv.2 c).2) :
    phaseImpossible q uv b c = true := by
  let packed := pairSlice q uv b c
  let reduced := RankOneClosure.close packed
  have pinned (a : Assignment) (board : reduced.1.Holds a) : a w = true := by
    have rank : RankOneClosure.Local reduced.1 [(w,true)] := by
      refine ⟨⟨[w],true⟩,fun a _ => ?_⟩
      simp [AffineEquation.Holds,Bool.zero_eq_false,Bool.add_eq_xor,Clause.eval_cons,Literal.eval]
    have h := rankOne_final_row (q := packed) (Ternary.unit_retained pin) rank board
    simpa [Clause.eval_cons,Literal.eval] using h
  have onBit (s : Bool) (used : [(w,false),(p,s)] ∈ (slice (slice q uv.1 b) uv.2 c).2)
      (a : Assignment) (board : reduced.1.Holds a) : a p = s := by
    rcases augment_retains_or_entails used with remaining | encoded
    · have local_ : RankOneClosure.Local reduced.1 [(w,false),(p,s)] := by
        refine ⟨⟨[p],s⟩,fun t h => ?_⟩
        simp [AffineEquation.Holds,Bool.zero_eq_false,Bool.add_eq_xor,Clause.eval_cons,Literal.eval,pinned t h]
      have holds := rankOne_final_row (q := packed) remaining local_ board
      simpa [Clause.eval_cons,Literal.eval,pinned a board] using holds
    · have base := RankOneClosure.iterate_board packed packed.2.length a board
      simpa [Clause.eval_cons,Literal.eval,pinned a board] using encoded a base
  have conflict : ¬ XORSAT.Satisfiable (settle packed).1 := by
    rintro ⟨a,on⟩
    have upper := RankOneClosure.iterate_board
      (Implication.strengthen (MinimumClause.normalize reduced)) _ a on
    have frame : reduced.1.Holds a := ((holds_append ..).mp upper).2
    exact Bool.false_ne_true ((onBit false no a frame).symm.trans (onBit true yes a frame))
  unfold phaseImpossible
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr (fun live => conflict ((XORSAT.solve_eq_true_iff _).mp live))

theorem learned_equality_of_opposed {q : Query} {u v : Nat}
    (order : u < v) (first : u ∈ q.2.distinctVars) (second : v ∈ q.2.distinctVars)
    (left : phaseImpossible q (u,v) false true = true)
    (right : phaseImpossible q (u,v) true false = true) :
    parityRow ((u,v),false) ∈ (Feedback.snapshot q).1 := by
  apply Feedback.snapshot_contains_initial (t := ((u,v),false))
    (Feedback.catalogue_exact.mpr ⟨first,second,order⟩)
  exact Feedback.offer_of_excluded (Bool.and_eq_true_iff.mpr ⟨left,right⟩)

end CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.AffineHull
