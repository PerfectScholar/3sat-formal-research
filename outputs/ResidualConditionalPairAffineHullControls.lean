import ResidualConditionalPairAffineHullWitness
import ResidualAffinePhaseMaskGramAlternationGuardedMatchingBarrier

namespace CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.AffineHull.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference (Nested)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded

set_option maxRecDepth 19000
set_option maxHeartbeats 7800000

def guardedEq (guard : Bool) (u v : Nat) : CNF Nat :=
  [[(0,guard),(u,false),(v,true)],[(0,guard),(v,false),(u,true)]]

def plain : CNF Nat :=
  guardedEq true 1 2 ++ guardedEq true 3 4 ++ guardedEq false 1 3 ++ guardedEq false 2 4

def plainQuery : Query := ([],plain)

def fourParity (rhs : Bool) : AffineEquation Nat := ⟨[1,2,3,4],rhs⟩

def colouring (phase x y : Bool) (v : Nat) : Bool :=
  if v = 0 then phase
  else if v = 1 then x
  else if v = 2 then (if phase then y else x)
  else if v = 3 then (if phase then x else y)
  else y

theorem colouring_model (phase x y : Bool) : plain.eval (colouring phase x y) = true := by
  cases phase <;> cases x <;> cases y <;> decide +kernel

theorem three_bit_witnesses :
    ∀ u ∈ plain.distinctVars,∀ v ∈ plain.distinctVars,∀ w ∈ plain.distinctVars,
      u < v → v < w → ∀ rhs : Bool,∃ phase x y : Bool,
      (colouring phase x y u ^^ (colouring phase x y v ^^ colouring phase x y w)) ≠ rhs := by
  decide +kernel

theorem plain_ternary_harvest_empty : Ternary.harvest plainQuery = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro eq he
  obtain ⟨u,hu,chosen⟩ := List.mem_flatMap.mp he
  obtain ⟨t,inside,rfl⟩ := List.mem_map.mp chosen
  obtain ⟨hv,hw,before,after⟩ := candidates_exact.mp (List.mem_filter.mp inside).1
  obtain ⟨phase,x,y,avoid⟩ := three_bit_witnesses u hu t.1.1 hv t.1.2 hw before after t.2
  let a := colouring phase x y
  have model : AffineUnitPropagation.Holds plainQuery a :=
    ⟨by simp [plainQuery,AffineSystem.Holds],colouring_model phase x y⟩
  have accepted := matched_sound (List.mem_filter.mp inside).2 model
  exact avoid (by simpa [a,ternaryRow,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false] using accepted)

theorem plain_ternary_fixed : Ternary.Closure.step plainQuery = plainQuery := by
  apply (Ternary.Closure.step_fixed_iff plainQuery).mpr
  rw [plain_ternary_harvest_empty]
  simp [Nested,AffineSystem.Holds]

private theorem pair_bits {F : Equations} {a : Assignment} {u v : Nat}
    (model : F.Holds a) (seen : parityRow ((u,v),false) ∈ F) : a u = a v :=
  Feedback.agrees_of_parity (model _ seen)

theorem four_from_crossed_pairings {q : Query}
    (leftFirst : parityRow ((1,2),false) ∈ (frames (q,0)).1)
    (leftLast : parityRow ((3,4),false) ∈ (frames (q,0)).1)
    (rightFirst : parityRow ((1,3),false) ∈ (frames (q,0)).2)
    (rightLast : parityRow ((2,4),false) ∈ (frames (q,0)).2) :
    Nested [fourParity false] (common (q,0)) := by
  apply (common_exact q 0 _).mpr
  constructor
  · intro a on e he
    obtain rfl := List.mem_singleton.mp he
    have h := pair_bits on leftFirst
    have k := pair_bits on leftLast
    cases one : a 1 <;> cases three : a 3 <;>
      simp_all [fourParity,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]
  · intro a on e he
    obtain rfl := List.mem_singleton.mp he
    have h := pair_bits on rightFirst
    have k := pair_bits on rightLast
    cases one : a 1 <;> cases two : a 2 <;>
      simp_all [fourParity,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]

private theorem plain_12 : parityRow ((1,2),false) ∈ (frames (plainQuery,0)).1 := by
  exact learned_equality_of_opposed (q := slice plainQuery 0 false)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem plain_34 : parityRow ((3,4),false) ∈ (frames (plainQuery,0)).1 := by
  exact learned_equality_of_opposed (q := slice plainQuery 0 false)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem plain_13 : parityRow ((1,3),false) ∈ (frames (plainQuery,0)).2 := by
  exact learned_equality_of_opposed (q := slice plainQuery 0 true)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem plain_24 : parityRow ((2,4),false) ∈ (frames (plainQuery,0)).2 := by
  exact learned_equality_of_opposed (q := slice plainQuery 0 true)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem plain_common_four : Nested [fourParity false] (common (plainQuery,0)) :=
  four_from_crossed_pairings plain_12 plain_34 plain_13 plain_24

def fan (guard : Bool) (u v r p : Nat) : CNF Nat :=
  [[(0,guard),(u,false),(r,true)],[(r,false),(v,true),(p,true)],[(r,false),(v,true),(p,false)]]

def masked : CNF Nat :=
  fan true 1 2 5 6 ++ fan true 2 1 7 8 ++
  fan true 3 4 9 10 ++ fan true 4 3 11 12 ++
  fan false 1 3 13 14 ++ fan false 3 1 15 16 ++
  fan false 2 4 17 18 ++ fan false 4 2 19 20

def maskedQuery : Query := ([],masked)

private theorem masked_matching (b : Bool) : Envelope.MatchingBarrier.PhaseShape 0 (masked.restrict 0 b) := by
  unfold Envelope.MatchingBarrier.PhaseShape Envelope.MatchingBarrier.Matching Envelope.MatchingBarrier.Wide
  cases b <;> decide +kernel

theorem masked_old_anchor_taut (a : Assignment) : (Envelope.atGuard maskedQuery 0).Holds a := by
  apply Envelope.join_contains
  apply (Envelope.pair_support ..).mpr
  cases pin : a 0 with
  | false => exact .inl ((Envelope.MatchingBarrier.normalSlice_has_only_pin (masked_matching false) a).mpr pin)
  | true => exact .inr ((Envelope.MatchingBarrier.normalSlice_has_only_pin (masked_matching true) a).mpr pin)

private theorem masked_12 : parityRow ((1,2),false) ∈ (frames (maskedQuery,0)).1 := by
  apply learned_equality_of_opposed (q := slice maskedQuery 0 false) (by decide)
    (by decide +kernel) (by decide +kernel)
  · exact phaseImpossible_of_relay_fan (w := 7) (p := 8)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact phaseImpossible_of_relay_fan (w := 5) (p := 6)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem masked_34 : parityRow ((3,4),false) ∈ (frames (maskedQuery,0)).1 := by
  apply learned_equality_of_opposed (q := slice maskedQuery 0 false) (by decide)
    (by decide +kernel) (by decide +kernel)
  · exact phaseImpossible_of_relay_fan (w := 11) (p := 12)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact phaseImpossible_of_relay_fan (w := 9) (p := 10)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem masked_13 : parityRow ((1,3),false) ∈ (frames (maskedQuery,0)).2 := by
  apply learned_equality_of_opposed (q := slice maskedQuery 0 true) (by decide)
    (by decide +kernel) (by decide +kernel)
  · exact phaseImpossible_of_relay_fan (w := 15) (p := 16)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact phaseImpossible_of_relay_fan (w := 13) (p := 14)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem masked_24 : parityRow ((2,4),false) ∈ (frames (maskedQuery,0)).2 := by
  apply learned_equality_of_opposed (q := slice maskedQuery 0 true) (by decide)
    (by decide +kernel) (by decide +kernel)
  · exact phaseImpossible_of_relay_fan (w := 19) (p := 20)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact phaseImpossible_of_relay_fan (w := 17) (p := 18)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem masked_common_four : Nested [fourParity false] (common (maskedQuery,0)) :=
  four_from_crossed_pairings masked_12 masked_34 masked_13 masked_24

private theorem four_not_taut : ¬ ∀ a : Assignment,(fourParity false).Holds a := by
  intro all
  have bad := all (fun v => v == 1)
  simp [fourParity,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false] at bad

theorem masked_strictly_strengthens_anchor :
    ¬ Nested (common (maskedQuery,0)) (Envelope.atGuard maskedQuery 0) := by
  intro no
  apply four_not_taut
  intro a
  exact masked_common_four a (no a (masked_old_anchor_taut a)) _ (List.mem_singleton_self _)

theorem plain_strictly_strengthens_ternary :
    ¬ Nested (strengthen plainQuery).1 (Ternary.Closure.fastClose plainQuery).1 := by
  rw [Ternary.Closure.fastClose_eq,Ternary.Closure.close,Function.iterate_fixed plain_ternary_fixed]
  intro no
  apply four_not_taut
  intro a
  have base : plainQuery.1.Holds a := by simp [plainQuery,AffineSystem.Holds]
  have learnt := ((strengthen_board_exact plainQuery a).mp (no a base)).1
  have guard : (common (plainQuery,0)).Holds a := fun e he =>
    learnt e (List.mem_flatMap.mpr ⟨0,by decide +kernel,he⟩)
  exact plain_common_four a guard _ (List.mem_singleton_self _)

def opposedQuery : Query := ([fourParity true],plain)

private theorem opposed_12 : parityRow ((1,2),false) ∈ (frames (opposedQuery,0)).1 := by
  exact learned_equality_of_opposed (q := slice opposedQuery 0 false)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem opposed_34 : parityRow ((3,4),false) ∈ (frames (opposedQuery,0)).1 := by
  exact learned_equality_of_opposed (q := slice opposedQuery 0 false)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem opposed_13 : parityRow ((1,3),false) ∈ (frames (opposedQuery,0)).2 := by
  exact learned_equality_of_opposed (q := slice opposedQuery 0 true)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem opposed_24 : parityRow ((2,4),false) ∈ (frames (opposedQuery,0)).2 := by
  exact learned_equality_of_opposed (q := slice opposedQuery 0 true)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem opposed_board_conflict : ¬ XORSAT.Satisfiable (strengthen opposedQuery).1 := by
  rintro ⟨a,model⟩
  obtain ⟨fresh,initial⟩ := (strengthen_board_exact opposedQuery a).mp model
  have has : (common (opposedQuery,0)).Holds a := fun e he =>
    fresh e (List.mem_flatMap.mpr ⟨0,by decide +kernel,he⟩)
  have even := four_from_crossed_pairings opposed_12 opposed_34 opposed_13 opposed_24 a has _
    (List.mem_singleton_self _)
  have odd := initial _ (List.mem_singleton_self _)
  exact Bool.false_ne_true (even.symm.trans odd)

theorem opposed_verdict : solve opposedQuery = some false := by
  let q := strengthen opposedQuery
  have stable : Ternary.Closure.step q = q := by
    apply (Ternary.Closure.step_fixed_iff q).mpr
    intro a model
    exact (opposed_board_conflict ⟨a,model⟩).elim
  have closed : Ternary.Closure.fastClose q = q := by
    rw [Ternary.Closure.fastClose_eq,Ternary.Closure.close,Function.iterate_fixed stable]
  apply Ternary.Closure.decide_of_board_unsat
  change ¬ XORSAT.Satisfiable (Ternary.Closure.fastClose q).1
  rw [closed]
  exact opposed_board_conflict

end CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.AffineHull.Controls
