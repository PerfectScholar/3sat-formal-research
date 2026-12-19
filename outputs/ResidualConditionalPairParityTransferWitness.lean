import ResidualConditionalPairParityTransfer

namespace CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 9000
set_option maxHeartbeats 2800000

private theorem beforeRankClose {q : Query} {a : Assignment}
    (h : (RankOneClosure.close q).1.Holds a) : q.1.Holds a := by
  have earlier (i : Nat) (board : ((RankOneClosure.step)^[i] q).1.Holds a) : q.1.Holds a := by
    induction i with
    | zero => exact board
    | succ i ih =>
      rw [Function.iterate_succ_apply'] at board
      exact ih (RankOneClosure.step_board board)
  exact earlier _ h

theorem unit_retained {q : Query} {l : Literal Nat} (given : [l] ∈ q.2) :
    [l] ∈ (augment q).2 := by
  apply List.mem_filter.mpr ⟨given,?_⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hit
  rcases List.mem_append.mp (List.contains_iff_mem.mp hit) with seen | seen
  · obtain ⟨e,_,eq⟩ := List.mem_map.mp seen
    cases eq
  · obtain ⟨e,_,eq⟩ := List.mem_map.mp seen
    cases eq

theorem phaseImpossible_of_restricted_units {q : Query} {uv : Edge} {b c : Bool} {w : Nat}
    (yes : [(w,true)] ∈ (slice (slice q uv.1 b) uv.2 c).2)
    (no : [(w,false)] ∈ (slice (slice q uv.1 b) uv.2 c).2) :
    phaseImpossible q uv b c = true := by
  let packed := pairSlice q uv b c
  have localUnit (s : Bool) : RankOneClosure.Local packed.1 [(w,s)] := by
    refine ⟨⟨[w],s⟩,fun a _ => ?_⟩
    simp [AffineEquation.Holds,Bool.zero_eq_false,Bool.add_eq_xor,Clause.eval_cons,Literal.eval]
  have conflict : ¬ XORSAT.Satisfiable (RankOneClosure.close packed).1 :=
    Feedback.rankOne_conflict_of_local_clash (unit_retained yes) (unit_retained no)
      (localUnit true) (localUnit false) (fun a _ yesNow noNow => by
        have both : a w = true ∧ a w = false := by
          simpa [Clause.eval_cons,Literal.eval] using And.intro yesNow noNow
        cases both.2.symm.trans both.1)
  have dead : ¬ XORSAT.Satisfiable (settle packed).1 := by
    rintro ⟨a,held⟩
    have graph := beforeRankClose held
    have board := ((holds_append ..).mp graph).2
    exact conflict ⟨a,board⟩
  unfold phaseImpossible
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr (fun h => dead ((XORSAT.solve_eq_true_iff _).mp h))

theorem relay_refutes {q : Query} {x y z w : Nat} {a b c : Bool}
    (xy : x < y) (yz : y < z) (zw : z < w)
    (main : [(x,!a),(y,!b),(w,true)] ∈ q.2) (relay : [(w,false),(z,!c)] ∈ q.2) :
    phaseImpossible (slice q x a) (y,z) b c = true := by
  have yx : y ≠ x := by omega
  have zx : z ≠ x := by omega
  have zy : z ≠ y := by omega
  have wx : w ≠ x := by omega
  have wy : w ≠ y := by omega
  have wz : w ≠ z := by omega
  have first1 : [(y,!b),(w,true)] ∈ (slice q x a).2 := CNF.mem_restrict.mpr
    ⟨_,main,by cases a <;> simp [Ne.symm yx,Ne.symm wx],by simp [yx,wx]⟩
  have first2 : [(w,false),(z,!c)] ∈ (slice q x a).2 := CNF.mem_restrict.mpr
    ⟨_,relay,by simp [Ne.symm wx,Ne.symm zx],by simp [wx,zx]⟩
  have second1 : [(w,true)] ∈ (slice (slice q x a) y b).2 := CNF.mem_restrict.mpr
    ⟨_,first1,by cases b <;> simp [Ne.symm wy],by simp [wy]⟩
  have second2 : [(w,false),(z,!c)] ∈ (slice (slice q x a) y b).2 := CNF.mem_restrict.mpr
    ⟨_,first2,by simp [Ne.symm wy,Ne.symm zy],by simp [wy,zy]⟩
  have last1 : [(w,true)] ∈ (slice (slice (slice q x a) y b) z c).2 := CNF.mem_restrict.mpr
    ⟨_,second1,by simp [Ne.symm wz],by simp [wz]⟩
  have last2 : [(w,false)] ∈ (slice (slice (slice q x a) y b) z c).2 := CNF.mem_restrict.mpr
    ⟨_,second2,by cases c <;> simp [Ne.symm wz],by simp [wz]⟩
  exact phaseImpossible_of_restricted_units last1 last2

def RelaySupport (f : CNF Nat) (x y z : Nat) (rhs : Bool) : Prop :=
  ∀ a b c : Bool,(a ^^ (b ^^ c)) ≠ rhs →
    ∃ w,z < w ∧ [(x,!a),(y,!b),(w,true)] ∈ f ∧ [(w,false),(z,!c)] ∈ f

theorem harvest_of_relay_support {q : Query} {x y z : Nat} {rhs : Bool}
    (xy : x < y) (yz : y < z)
    (liveX : x ∈ q.2.distinctVars) (liveY : y ∈ q.2.distinctVars) (liveZ : z ∈ q.2.distinctVars)
    (liveInSlice : ∀ a : Bool,y ∈ (slice q x a).2.distinctVars ∧ z ∈ (slice q x a).2.distinctVars)
    (support : RelaySupport q.2 x y z rhs) :
    ternaryRow x ((y,z),rhs) ∈ harvest q := by
  have rejected {a b c : Bool} (bad : (a ^^ (b ^^ c)) ≠ rhs) :
      phaseImpossible (slice q x a) (y,z) b c = true := by
    obtain ⟨w,after,main,relay⟩ := support a b c bad
    exact relay_refutes xy yz after main relay
  have learnt (a : Bool) :
      parityRow ((y,z),a ^^ rhs) ∈ (Feedback.snapshot (slice q x a)).1 := by
    have live := liveInSlice a
    apply Feedback.snapshot_contains_initial (q := slice q x a)
        (t := ((y,z),a ^^ rhs)) (Feedback.catalogue_exact.mpr ⟨live.1,live.2,yz⟩)
    apply Feedback.offer_of_excluded
    cases a <;> cases rhs
    · exact Bool.and_eq_true_iff.mpr ⟨rejected (by decide),rejected (by decide)⟩
    · exact Bool.and_eq_true_iff.mpr ⟨rejected (by decide),rejected (by decide)⟩
    · exact Bool.and_eq_true_iff.mpr ⟨rejected (by decide),rejected (by decide)⟩
    · exact Bool.and_eq_true_iff.mpr ⟨rejected (by decide),rejected (by decide)⟩
  apply harvest_contains liveX (candidates_exact.mpr ⟨liveY,liveZ,xy,yz⟩)
  refine Bool.and_eq_true_iff.mpr ⟨Feedback.known_exact.mpr ?_,Feedback.known_exact.mpr ?_⟩
  · intro a base
    exact base _ (by simpa [frames] using learnt false)
  · intro a base
    exact base _ (by simpa [frames] using learnt true)

end CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary
