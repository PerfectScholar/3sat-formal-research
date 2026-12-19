import ResidualAlternatingCycleParitySwitch

/-! The compiled join of the two matching frames is exactly even parity.
The ternary predecessor is fixed even though the unrestricted join is not. -/
namespace CanonicalResidual.AlternatingCycleParity

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance
open CanonicalResidual.OppositeBinaryBalance.Feedback (parityRow)
open CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary (frames)
open CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.AffineHull
  (common common_exact common_model learned_equality_of_opposed rankOne_final_row augment_retains_or_entails)
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference (Nested)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 9000
set_option maxHeartbeats 2600000

private theorem phaseImpossible_of_empty {q : Query} {uv : Edge} {b c : Bool}
    (hit : [] ∈ (slice (slice q uv.1 b) uv.2 c).2) :
    phaseImpossible q uv b c = true := by
  let packed := pairSlice q uv b c
  have conflict : ¬ XORSAT.Satisfiable (settle packed).1 := by
    rintro ⟨a,on⟩
    have upper := RankOneClosure.iterate_board
      (Implication.strengthen (MinimumClause.normalize (RankOneClosure.close packed))) _ a on
    have frame : (RankOneClosure.close packed).1.Holds a := ((holds_append ..).mp upper).2
    rcases augment_retains_or_entails hit with remaining | encoded
    · have localEmpty : RankOneClosure.Local (RankOneClosure.close packed).1 [] :=
        ⟨⟨[],true⟩,fun _ _ => by simp [AffineEquation.Holds,Bool.zero_eq_false]⟩
      have impossible := rankOne_final_row (q := packed) remaining localEmpty frame
      cases impossible
    · have old := RankOneClosure.iterate_board packed packed.2.length a frame
      have impossible := encoded a old
      cases impossible
  unfold phaseImpossible
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr (fun h => conflict ((XORSAT.solve_eq_true_iff _).mp h))

private theorem refutes_opposed_bits {q : Query} {u v : Nat} (order : u < v) (b : Bool)
    (row : [(u,!b),(v,b)] ∈ q.2 ∨ [(v,b),(u,!b)] ∈ q.2) :
    phaseImpossible q (u,v) b (!b) = true := by
  have different : u ≠ v := Nat.ne_of_lt order
  have unit : [(v,b)] ∈ (slice q u b).2 := by
    rcases row with forward | reverse
    · exact CNF.mem_restrict.mpr
        ⟨_,forward,by cases b <;> simp [different],by simp [Ne.symm different]⟩
    · exact CNF.mem_restrict.mpr
        ⟨_,reverse,by cases b <;> simp [different],by simp [Ne.symm different]⟩
  apply phaseImpossible_of_empty
  exact CNF.mem_restrict.mpr ⟨_,unit,by cases b <;> simp,by simp⟩

private theorem learned_eq_from_binary {q : Query} {u v : Nat} (order : u < v)
    (forward : [(u,false),(v,true)] ∈ q.2) (reverse : [(v,false),(u,true)] ∈ q.2) :
    parityRow ((u,v),false) ∈ (Feedback.snapshot q).1 := by
  apply learned_equality_of_opposed order
  · exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,forward,false,by simp⟩)
  · exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,forward,true,by simp⟩)
  · exact refutes_opposed_bits order false (.inr reverse)
  · exact refutes_opposed_bits order true (.inl forward)

private theorem consecutive_order {n s : Nat} {e : Edge} (used : e ∈ consecutive s n) :
    e.1 < e.2 := by
  induction n generalizing s with
  | zero => exact (List.not_mem_nil used).elim
  | succ n ih =>
    rcases List.mem_cons.mp used with rfl | tail
    · exact Nat.lt_succ_self s
    · exact ih tail

private theorem edge_order {n : Nat} {b : Bool} {e : Edge} (used : e ∈ matching n b) :
    e.1 < e.2 := by
  cases b
  · exact consecutive_order used
  · cases n with
    | zero => exact (List.not_mem_nil used).elim
    | succ k =>
      rcases List.mem_append.mp used with internal | wrap
      · exact consecutive_order internal
      · obtain rfl := List.mem_singleton.mp wrap
        change 1 < 2*(k+1)
        omega

private theorem source_matching_row {n : Nat} {b : Bool} {e : Edge} {r : Clause Nat}
    (used : e ∈ matching n b) (inEdge : r ∈ guardEq (!b) e) : r ∈ source n := by
  cases b
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,used,inEdge⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,used,inEdge⟩)

theorem learnt_matching {n : Nat} {b : Bool} {e : Edge} (used : e ∈ matching n b) :
    parityRow (e,false) ∈ (Feedback.snapshot (slice (input n) 0 b)).1 := by
  have names := terms_of_edge used
  have left : e.1 ≠ 0 := by have := names.1.1; omega
  have right : e.2 ≠ 0 := by have := names.2.1; omega
  have forward : [(0,!b),(e.1,false),(e.2,true)] ∈ (input n).2 :=
    source_matching_row used (by simp [guardEq])
  have reverse : [(0,!b),(e.2,false),(e.1,true)] ∈ (input n).2 :=
    source_matching_row used (by simp [guardEq])
  exact learned_eq_from_binary (edge_order used)
    (CNF.mem_restrict.mpr ⟨_,forward,by cases b <;> simp [Ne.symm left,Ne.symm right],by simp [left,right]⟩)
    (CNF.mem_restrict.mpr ⟨_,reverse,by cases b <;> simp [Ne.symm left,Ne.symm right],by simp [left,right]⟩)

private theorem phase_entails_ring {n : Nat} {a : Assignment} {b : Bool}
    (state : (Feedback.snapshot (slice (input n) 0 b)).1.Holds a) :
    AffineSystem.Holds [ringEquation n] a := by
  intro r used
  obtain rfl := List.mem_singleton.mp used
  exact even_when_phase_equal (b := b) fun e used =>
    Feedback.agrees_of_parity (state _ (learnt_matching used))

theorem common_exact_ring (n : Nat) (a : Assignment) :
    (common (input n,0)).Holds a ↔ intervalParity 1 (2*n) a = false := by
  have entail : Nested [ringEquation n] (common (input n,0)) :=
    (common_exact (input n) 0 [ringEquation n]).mpr
      ⟨fun _ model => phase_entails_ring (b := false) model,
        fun _ model => phase_entails_ring (b := true) model⟩
  refine ⟨fun model => entail a model _ List.mem_cons_self,?_⟩
  apply even_entails_every_source_equation
  intro a model
  exact common_model 0 (q := input n) ⟨by simp [input,AffineSystem.Holds],model⟩

theorem source_is_width_three (n : Nat) :
    ∀ r ∈ source n,r.length = 3 := by
  intro r used
  have rowWidth {p : Bool} {e : Edge} (need : r ∈ guardEq p e) : r.length = 3 := by
    simp only [guardEq,List.mem_cons,List.not_mem_nil,or_false] at need
    rcases need with rfl | rfl <;> rfl
  rcases List.mem_append.mp used with onLeft | onRight
  · exact rowWidth (List.mem_flatMap.mp onLeft).choose_spec.2
  · exact rowWidth (List.mem_flatMap.mp onRight).choose_spec.2

theorem source_satisfiable (n : Nat) : (source n).Satisfiable :=
  ⟨zero,(source_exact n zero).mpr (fun _ _ => rfl)⟩

theorem one_row_attains_width (n : Nat) :
    (ringEquation n).vars.length = 2*n ∧
      ∀ a : Assignment,AffineSystem.Holds [ringEquation n] a ↔ (common (input n,0)).Holds a := by
  refine ⟨List.length_range',fun a => ?_⟩
  rw [common_exact_ring]
  constructor
  · exact fun h => h _ List.mem_cons_self
  · intro even r used
    obtain rfl := List.mem_singleton.mp used
    exact even

private theorem one_is_odd {n : Nat} (positive : 0 < n) :
    intervalParity 1 (2*n) (fun p => p == 1) = true := by
  have zeros (xs : List Nat) (away : ∀ x ∈ xs, x ≠ 1) :
      (xs.map (fun p => p == 1)).sum = false := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,beq_false_of_ne (away x List.mem_cons_self),
        ih (fun y used => away y (List.mem_cons_of_mem _ used))]
      rfl
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [intervalParity,show 2*(i+1) = 2*i+2 by omega,List.range'_succ,List.map_cons,List.sum_cons,zeros]
  · rfl
  · intro p used
    have ends := List.mem_range'_1.mp used
    omega

theorem equivalent_board_needs_every_terminal_in_a_row (n : Nat) (positive : 0 < n)
    (B : Equations) (same : ∀ a : Assignment,B.Holds a ↔ (common (input n,0)).Holds a) :
    ∃ r ∈ B,∀ v ∈ List.range' 1 (2*n),v ∈ r.vars := by
  by_contra! missing
  let odd : Assignment := fun p => p == 1
  have board : B.Holds odd := by
    intro r used
    obtain ⟨v,onRing,notOnRow⟩ := missing r used
    apply missing_name_allows_completion onRing notOnRow _ odd
    intro a even
    exact ((same a).mpr ((common_exact_ring n a).mpr even)) r used
  have even := (common_exact_ring n odd).mp ((same odd).mp board)
  exact Bool.false_ne_true (even.symm.trans (one_is_odd positive))

theorem equivalent_board_width_at_least (n : Nat) (positive : 0 < n)
    (B : Equations) (same : ∀ a : Assignment,B.Holds a ↔ (common (input n,0)).Holds a) :
    ∃ r ∈ B,2*n ≤ r.vars.length := by
  obtain ⟨r,used,names⟩ := equivalent_board_needs_every_terminal_in_a_row n positive B same
  have size := (List.nodup_range' (s := 1) (n := 2*n)).length_le_of_subset names
  rw [List.length_range'] at size
  exact ⟨r,used,size⟩

private theorem harvested_width {q : Query} {r : AffineEquation Nat} (used : r ∈ Feedback.Ternary.harvest q) :
    r.vars.length = 3 := by
  obtain ⟨u,_,fromAnchor⟩ := List.mem_flatMap.mp used
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp fromAnchor
  rfl

theorem ternary_fixed (n : Nat) (large : 2 ≤ n) :
    Feedback.Ternary.Closure.step (input n) = input n := by
  apply (Feedback.Ternary.Closure.step_fixed_iff _).mpr
  intro a _ r used
  apply short_equation_is_taut (s := 1) (k := 2*n) _ _ a
  · rw [harvested_width used]
    omega
  · intro w even
    have suitable : (Feedback.Ternary.harvest (input n)).Holds w := by
      apply even_entails_every_source_equation _ even
      intro x xModel e eUsed
      obtain ⟨u,_,fromAnchor⟩ := List.mem_flatMap.mp eUsed
      exact Feedback.Ternary.fromAnchor_sound (q := input n) (u := u)
        ⟨by simp [input,AffineSystem.Holds],xModel⟩ e fromAnchor
    exact suitable r used

theorem join_strict_on_ternary_fixed (n : Nat) (large : 2 ≤ n) :
    Feedback.Ternary.Closure.step (input n) = input n ∧
    ∃ a : Assignment,(input n).1.Holds a ∧ ¬ (common (input n,0)).Holds a := by
  refine ⟨ternary_fixed n large,fun p => p == 1,by simp [input,AffineSystem.Holds],?_⟩
  intro holds
  have even := (common_exact_ring _ _).mp holds
  exact Bool.false_ne_true (even.symm.trans (one_is_odd (by omega)))

end CanonicalResidual.AlternatingCycleParity
