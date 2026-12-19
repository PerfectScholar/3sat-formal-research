import ResidualContextGroundDenialFeedback
import ResidualContextGroundConditionedBinaryBarrier

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.Controls

open Cslib.Logic.PL Cslib.Complexity PhaseJoin BinaryTorsoPath
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open AffineClauseVolume (literal_false)
open PinSummary.ExteriorScope

set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
attribute [local irreducible] prepare refutes close tick

private theorem denied_bit {r : Clause Nat} {a : Nat → Bool} (off : r.eval a = false)
    {l : Literal Nat} (used : l ∈ r) : a l.1 = !l.2 := by
  apply (literal_false l a).mp
  exact Bool.eq_false_iff.mpr (List.any_eq_false.mp off l used)

private theorem parity_zero (names : List Nat) (a : Nat → Bool) (all : ∀ v ∈ names,a v = false) :
    (names.map a).sum = false := by
  induction names with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.map_cons,List.sum_cons,all v List.mem_cons_self,ih (fun w hw => all w (List.mem_cons_of_mem _ hw))]
    rfl

private theorem excludes_sign (s : Mixed) {x y : Nat}
    (lx : (x,true) ∈ (prepare s).2.1) (ry : (y,false) ∈ (prepare s).2.1)
    (apart : ∀ a, (Relaxation.binaryFrame s).eval a = true → a x = true → a y = false) :
    (y,true) ∈ GuardImplicationTable.read (prepare s).2.2 (x,true) := by
  rw [read_exclusions s lx,exclusions]
  have thin : ∀ c ∈ Relaxation.binaryFrame s,c.length ≤ 2 :=
    fun _ used => of_decide_eq_true (List.mem_filter.mp used).2
  have edge := (GuardImplicationTable.precedes_exact thin (x,true) (y,false)).mpr
    (fun a model ax => beq_iff_eq.mpr (apart a model (beq_iff_eq.mp ax)))
  exact List.mem_map.mpr ⟨(y,false),List.mem_filter.mpr ⟨ry,edge⟩,rfl⟩

theorem opposite_odd_supports_refute (s : Mixed) {r : Clause Nat} (used : r ∈ s.2 ∨ r = [])
    (left right : List Nat)
    (leftScope : ∀ x ∈ left,(x,true) ∈ (prepare s).2.1)
    (rightScope : ∀ y ∈ right,(y,false) ∈ (prepare s).2.1)
    (cross : ∀ x ∈ left,∀ y ∈ right,∀ a, (Relaxation.binaryFrame s).eval a = true → a x = true → a y = false)
    (odd : ∀ a, (Conditioned.core s).Holds a → r.eval a = false →
      (⟨left,true⟩ : AffineEquation Nat).Holds a ∧ (⟨right,true⟩ : AffineEquation Nat).Holds a) :
    refutes (prepare s) r = true := by
  have stable := close_fixed (prepare s) r
  have knownScope := (close_sublist (prepare s) r).subset
  have learned (x : Nat) (chosen : x ∈ left) : (x,true) ∈ close (prepare s) r := by
    rw [← stable]
    apply (learned_exact s used knownScope).mpr
    refine ⟨leftScope x chosen,Or.inr ?_⟩
    rintro ⟨a,model,off,failed⟩
    have a0 (y : Nat) (inside : y ∈ right) : a y = false :=
      denied_bit failed (excludes_sign s (leftScope x chosen) (rightScope y inside) (cross x chosen y inside))
    have contradiction := (odd a model ((denial_append ..).mp off).1).2
    change (right.map a).sum = true at contradiction
    exact Bool.false_ne_true ((parity_zero right a a0).symm.trans contradiction)
  apply Bool.eq_true_of_not_eq_false
  intro live
  obtain ⟨a,model,off,no⟩ := (closed_extension s used).mp live
  have a0 (x : Nat) (inside : x ∈ left) : a x = false := denied_bit no (learned x inside)
  have contradiction := (odd a model off).1
  change (left.map a).sum = true at contradiction
  exact Bool.false_ne_true ((parity_zero left a a0).symm.trans contradiction)

private abbrev left : List Nat := [0,1,2]
private abbrev right : List Nat := [3,4,5]

private theorem phase_odd {a : Nat → Bool} (model : Conditioned.Barrier.board.Holds a)
    (signal : a 6 = true) :
    (⟨left,true⟩ : AffineEquation Nat).Holds a ∧ (⟨right,true⟩ : AffineEquation Nat).Holds a := by
  refine ⟨model _ List.mem_cons_self,?_⟩
  have u := model (⟨[3,4,9],false⟩ : AffineEquation Nat) (List.mem_cons_of_mem _ List.mem_cons_self)
  have v := model (⟨[5,6,9],false⟩ : AffineEquation Nat)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  change a 3 + (a 4 + (a 9 + 0)) = false at u
  change a 5 + (a 6 + (a 9 + 0)) = false at v
  change a 3 + (a 4 + (a 5 + 0)) = true
  cases a3 : a 3 <;> cases a4 : a 4 <;> cases a5 : a 5 <;> cases a9 : a 9 <;> simp_all [Bool.add_eq_xor]

private theorem cross_rows (s : Mixed) (embedded : Conditioned.Barrier.frame ⊆ Relaxation.binaryFrame s)
    (x : Nat) (hx : x ∈ left) (y : Nat) (hy : y ∈ right) {a : Nat → Bool}
    (frame : (Relaxation.binaryFrame s).eval a = true) (selected : a x = true) : a y = false := by
  have used : [(x,false),(y,false)] ∈ Conditioned.Barrier.frame :=
    List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem hy⟩
  have row := (CNF.eval_eq_true_iff ..).mp frame _ (embedded used)
  simpa only [Clause.eval_cons,Clause.eval_nil,Literal.eval_eq_true_iff,Bool.or_false,Bool.or_eq_true,
    selected,Bool.true_eq_false,false_or] using row

private theorem includes_frame (s : Mixed) (rows : Conditioned.Barrier.frame ⊆ s.2) :
    Conditioned.Barrier.frame ⊆ Relaxation.binaryFrame s := by
  intro c used
  refine List.mem_filter.mpr ⟨rows used,?_⟩
  obtain ⟨x,_,more⟩ := List.mem_flatMap.mp used
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp more
  rfl

private theorem scopes (s : Mixed) (inside : Conditioned.Barrier.frame ⊆ Relaxation.binaryFrame s) :
    (∀ x ∈ left,(x,true) ∈ (prepare s).2.1) ∧ (∀ y ∈ right,(y,false) ∈ (prepare s).2.1) := by
  have pool (l : Literal Nat) : l ∈ (prepare s).2.1 ↔ l.1 ∈ (Relaxation.binaryFrame s).vars := by
    rw [prepare,GuardImplicationTable.vertices_mem]
  constructor
  · intro x hx
    have used : [(x,false),(3,false)] ∈ Conditioned.Barrier.frame :=
      List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem (show 3 ∈ right by simp)⟩
    exact (pool _).mpr (CNF.mem_vars.mpr ⟨_,inside used,false,by simp⟩)
  · intro y hy
    have used : [(0,false),(y,false)] ∈ Conditioned.Barrier.frame :=
      List.mem_flatMap.mpr ⟨0,(show 0 ∈ left from List.mem_cons_self),List.mem_map_of_mem hy⟩
    exact (pool _).mpr (CNF.mem_vars.mpr ⟨_,inside used,false,by simp⟩)

theorem barrier_resolved : refutes (prepare Conditioned.Barrier.source) Conditioned.Barrier.target = true := by
  let s := Conditioned.Barrier.source
  have rows : Conditioned.Barrier.frame ⊆ Relaxation.binaryFrame s :=
    includes_frame s (fun c hc => List.mem_append_left _ hc)
  have present : Conditioned.Barrier.target ∈ s.2 := List.mem_append_right _ List.mem_cons_self
  obtain ⟨ls,rs⟩ := scopes s rows
  apply opposite_odd_supports_refute s (.inl present) left right ls rs
    (fun x hx y hy _ => cross_rows s rows x hx y hy)
  intro a model denial
  have pin : a 6 = true := denied_bit denial (l := (6,false)) (by simp [Conditioned.Barrier.target])
  have board : s.1.Holds a := fun e he => model e (List.mem_append_left _ (List.mem_append_left _ he))
  exact phase_odd board pin

theorem original_barrier_target_deleted :
    Conditioned.Barrier.target ∉ (pruneWith (prepare (Raw.decode Conditioned.Barrier.raw)) (Raw.decode Conditioned.Barrier.raw)).2 := by
  rw [Conditioned.Barrier.raw_decode]
  intro kept
  have test := (List.mem_filter.mp kept).2
  change (!drop (prepare Conditioned.Barrier.source) Conditioned.Barrier.target) = true at test
  have wide : Prune.ternary Conditioned.Barrier.target = true := rfl
  simp only [drop,wide,barrier_resolved,Bool.true_and,Bool.not_true] at test
  contradiction

def porous : Mixed :=
  (Conditioned.Barrier.board,Conditioned.Barrier.frame.take 8 ++ [Conditioned.Barrier.target])

theorem removed_edge_keeps_countermodel :
    ∃ a : Nat → Bool, porous.1.Holds a ∧
      (Relaxation.binaryFrame porous).eval a = true ∧ Conditioned.Barrier.target.eval a = false := by
  let a (v : Nat) := v == 2 || v == 5 || v == 6
  exact ⟨a,(AffineRows.test_exact _ a).mp (by decide +kernel),by decide +kernel,by decide +kernel⟩

theorem porous_target_retained : Conditioned.Barrier.target ∈ (pruneWith (prepare porous) porous).2 := by
  have listed : Conditioned.Barrier.target ∈ porous.2 := List.mem_append_right _ List.mem_cons_self
  refine List.mem_filter.mpr ⟨listed,?_⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro dropped
  obtain ⟨a,h,f,denial⟩ := removed_edge_keeps_countermodel
  exact Bool.false_ne_true (denial.symm.trans (refutes_sound porous (.inl listed) (Bool.and_eq_true_iff.mp dropped).2 h f))

def forced : Mixed := (Conditioned.Barrier.board,Conditioned.Barrier.frame ++ [[(6,true)]])
def forcedRaw : CNF Nat := AffineScopedImage.reify Conditioned.Barrier.gates forced.2

theorem forced_raw_decode : Raw.decode forcedRaw = forced := by
  apply beq_iff_eq.mp
  decide +kernel

theorem forced_raw_width : ∀ r ∈ forcedRaw,r.length ≤ 3 := by
  have width : forcedRaw.all (fun r => Decidable.decide (r.length ≤ 3)) = true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp width r hr)

theorem pinned_case_refutes : refutes (prepare forced) [] = true := by
  have inside : Conditioned.Barrier.frame ⊆ Relaxation.binaryFrame forced :=
    includes_frame forced fun _ hc => List.mem_append_left _ hc
  have pin : [(6,true)] ∈ Relaxation.binaryFrame forced :=
    List.mem_filter.mpr ⟨List.mem_append_right _ List.mem_cons_self,rfl⟩
  have thin : ∀ c ∈ Relaxation.binaryFrame forced,c.length ≤ 2 :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have unit : (⟨[6],true⟩ : AffineEquation Nat) ∈
      AffineFrameConsequences.hull (Relaxation.binaryFrame forced) := by
    apply (AffineFrameConsequences.hull_iff thin _).mpr
    refine ⟨by simp,?_ ,?_⟩
    · intro v hv
      obtain rfl := List.mem_singleton.mp hv
      exact CNF.mem_vars.mpr ⟨_,pin,true,by simp⟩
    · intro a model
      have holds := (CNF.eval_eq_true_iff ..).mp model _ pin
      simpa [AffineEquation.Holds,Clause.eval_cons,Literal.eval] using holds
  obtain ⟨ls,rs⟩ := scopes forced inside
  apply opposite_odd_supports_refute forced (.inr rfl) left right ls rs
    (fun x hx y hy _ => cross_rows forced inside x hx y hy)
  intro a model _
  have signal := model _ (List.mem_append_left _ (List.mem_append_right _ unit))
  have bit : a 6 = true := by simpa [AffineEquation.Holds] using signal
  exact phase_odd (fun e he => model e (List.mem_append_left _ (List.mem_append_left _ he))) bit

theorem forced_raw_rejected (rank cap held width : Nat) :
    solveCNF rank cap held width forcedRaw = some false := by
  have checked : attempt rank cap held width (Raw.decode forcedRaw) = some false := by
    rw [forced_raw_decode,attempt,pinned_case_refutes,ite_eq_left rfl]
  rw [solveCNF,checked,Option.orElse_some]

def twoRound : Mixed :=
  ([⟨[0,1,2],true⟩,⟨[3,4],false⟩],
    [[(0,false),(3,false)],[(1,false),(3,false)],[(2,false),(3,false)],[(2,false),(4,false)]])

private theorem two_round_names : (prepare twoRound).2.1 = GuardImplicationTable.vertices twoRound.2 := by
  rw [prepare]
  apply beq_iff_eq.mp
  decide +kernel

private theorem first_round_X : (3,true) ∈ tick (prepare twoRound) [] [] := by
  apply (learned_exact twoRound (.inr rfl) (List.nil_subset _)).mpr
  have lx : (3,true) ∈ (prepare twoRound).2.1 := by rw [two_round_names]; decide +kernel
  refine ⟨lx,Or.inr ?_⟩
  rintro ⟨a,ambient,_,off⟩
  have zero (v : Nat) (used : v ∈ left) : a v = false := by
    have ry : (v,false) ∈ (prepare twoRound).2.1 := by
      rw [two_round_names]
      rcases List.mem_cons.mp used with rfl | more
      · decide +kernel
      · rcases List.mem_pair.mp more with rfl | rfl <;> decide +kernel
    have listed : [(v,false),(3,false)] ∈ Relaxation.binaryFrame twoRound := by
      rcases List.mem_cons.mp used with rfl | more
      · decide +kernel
      · rcases List.mem_pair.mp more with rfl | rfl <;> decide +kernel
    have implies : ∀ b, (Relaxation.binaryFrame twoRound).eval b = true → b 3 = true → b v = false := by
      intro b frame signal
      have row := (CNF.eval_eq_true_iff ..).mp frame _ listed
      simpa [Clause.eval_cons,Literal.eval,signal] using row
    exact denied_bit off (excludes_sign twoRound lx ry implies)
  have odd : (left.map a).sum = true :=
    ambient ⟨left,true⟩ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
  exact Bool.false_ne_true ((parity_zero left a zero).symm.trans odd)

private def witness (v : Nat) : Bool := v == 0 || v == 3 || v == 4

private theorem witness_board : (Conditioned.core twoRound).Holds witness := by
  apply (AffineRelativeBasis.holds_append ..).mpr
  constructor
  · apply (AffineRelativeBasis.holds_append ..).mpr
    constructor
    · exact (AffineRows.test_exact _ _).mp (by decide +kernel)
    · intro e he
      have thin : ∀ c ∈ Relaxation.binaryFrame twoRound,c.length ≤ 2 :=
        fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
      have inside : Relaxation.binaryFrame twoRound ⊆ Conditioned.Barrier.frame := by
        have all : (Relaxation.binaryFrame twoRound).all Conditioned.Barrier.frame.contains = true := by decide +kernel
        exact fun _ h => List.contains_iff_mem.mp (List.all_eq_true.mp all _ h)
      exact (AffineFrameFeedback.Examples.no_nontrivial_affine_summary inside e).mp
        ((AffineFrameConsequences.hull_iff thin e).mp he).2.2 witness
  · intro e used
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
    change witness v + (witness v + 0) = false
    rw [add_zero,BooleanRing.add_self]
    rfl

private theorem first_round_Y_retained : (4,true) ∉ tick (prepare twoRound) [] [] := by
  have ly : (4,true) ∈ (prepare twoRound).2.1 := by rw [two_round_names]; decide +kernel
  intro learned
  rcases ((learned_exact twoRound (.inr rfl) (List.nil_subset _)).mp learned).2 with empty | failed
  · simp at empty
  · apply failed
    refine ⟨witness,witness_board,rfl,?_⟩
    apply Bool.eq_false_iff.mpr
    intro live
    obtain ⟨l,used,active⟩ := (Clause.eval_eq_true_iff ..).mp live
    let zero (v : Nat) := v == 0 || v == 4
    let one (v : Nat) := v == 3 || v == 4
    have zeroOff := exclusions_follow twoRound ly (a := zero) (by decide +kernel) (by decide +kernel)
    have oneOff := exclusions_follow twoRound ly (a := one) (by decide +kernel) (by decide +kernel)
    have bit : witness l.1 = !l.2 := by
      by_cases signal : l.1 = 3
      · have same : witness l.1 = one l.1 := by rw [signal]; rfl
        exact same.trans (denied_bit oneOff used)
      · have hidden : (l.1 == 3) = false := beq_eq_false_iff_ne.mpr signal
        have same : witness l.1 = zero l.1 := by simp [witness,zero,hidden]
        exact same.trans (denied_bit zeroOff used)
    rw [bit] at active
    have no : (!l.2) ≠ l.2 := by cases l.2 <;> decide
    exact no active

theorem second_round_learns_new_sign :
    (4,true) ∉ tick (prepare twoRound) [] [] ∧
      (4,true) ∈ tick (prepare twoRound) [] (tick (prepare twoRound) [] []) := by
  refine ⟨first_round_Y_retained,?_⟩
  let previous := tick (prepare twoRound) [] []
  have ly : (4,true) ∈ (prepare twoRound).2.1 := by rw [two_round_names]; decide +kernel
  apply (learned_exact twoRound (.inr rfl) (tick_sublist ..).subset).mpr
  refine ⟨ly,Or.inr ?_⟩
  rintro ⟨a,ambient,old,off⟩
  have wasFalse := (denial_append [] previous a).mp old |>.2
  have ax : a 3 = false := denied_bit wasFalse first_round_X
  have yes : (4,false) ∈ GuardImplicationTable.read (prepare twoRound).2.2 (4,true) := by
    rw [read_exclusions twoRound ly,exclusions]
    refine List.mem_map.mpr ⟨(4,true),List.mem_filter.mpr ⟨ly,?_⟩,rfl⟩
    apply (GuardImplicationTable.precedes_exact (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2) _ _).mpr
    exact fun _ _ yes => yes
  have ay : a 4 = true := denied_bit off yes
  have same : a 3 + (a 4 + 0) = false := ambient ⟨[3,4],false⟩
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  rw [ax,ay] at same
  contradiction

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.Controls
