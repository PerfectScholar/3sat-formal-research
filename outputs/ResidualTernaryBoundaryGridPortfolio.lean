import ResidualTernaryBoundaryGridLimit
import ResidualTernaryControlBoundaryWideExamples

/-! The same grids remain undecided by the full bounded-control fallback sequence. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch.Grid

open Cslib.Logic.PL Cslib.Complexity
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize)

private theorem singleton_bank (m : Nat) : Feedback.SingletonBank (prepare (raw m)) := by
  intro p hp
  rw [start] at hp
  obtain ⟨⟨i,j,b⟩,_,rfl⟩ := List.mem_map.mp hp
  let r : Row := (triple (i,j,b),(0,false))
  exact ⟨r,(DistinctPrefix.single_block (triple (i,j,b)) 0).symm,distinct_names i j⟩

private theorem frame (m : Nat) (a : Assignment) : (prepare (raw m)).1.eval a = true := by
  rw [start]
  rfl

private theorem bank_count (m : Nat) : (prepare (raw m)).2.length = 2*m*m := by rw [start]; exact bank_size m

private theorem solve_frame (s : State) (valid : CheckedInput s) (a : Assignment)
    (yes : s.1.eval a = true) : TwoSAT.solve s.1 = true :=
  (TwoSAT.solve_eq_true_iff_mem _).mpr (mem_TwoSAT.mpr ⟨valid.1,a,yes⟩)

private theorem finish_big {s : State} {cap : Nat} (solve : TwoSAT.solve s.1 = true)
    (tooMany : cap < s.2.length) : finish cap s = none := by
  simp [finish,solve,Nat.not_le.mpr tooMany]

private theorem count_large {m : Nat} (large : 2 ≤ m) : 2 < 2*m*m := by
  have h : 2*m ≤ 2*m*m := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*m) (show 1 ≤ m by omega)
  exact (show 2 < 2*m by omega).trans_le h

set_option maxHeartbeats 1000000 in
theorem feedback_declines {m cap : Nat} (tooMany : cap < 2*m*m) : Feedback.attempt cap (raw m) = none := by
  let s := prepare (raw m)
  have valid : CheckedInput s := load_checked _
  have keeps : (Feedback.residual s).2 = s.2 := Feedback.singleton_residual_bank valid (singleton_bank m) (frame m)
  have binary : CheckedInput (Feedback.residual s) := Feedback.residual_checked valid
  have yes : (Feedback.residual s).1.eval (fun _ => false) = true :=
    Feedback.singleton_train_taut valid (singleton_bank m) (frame m) _
  have count : (Feedback.residual s).2.length = 2*m*m := by rw [keeps]; exact bank_count m
  change finish cap (Feedback.residual s) = none
  have large : cap < (Feedback.residual s).2.length := count.symm ▸ tooMany
  exact finish_big (solve_frame _ binary _ yes) large

set_option maxHeartbeats 1000000 in
theorem pairwise_declines {m cap : Nat} (large : 2 ≤ m) (tooMany : cap < 2*m*m) :
    Feedback.Pairwise.attempt cap (raw m) = none := by
  let s := prepare (raw m)
  have valid : CheckedInput s := load_checked _
  have joint : JointTwoPins s.2 := by simpa only [s,start] using pins m
  have pairs : Feedback.Pairwise.TwoPins s := by
    intro b hb c hc x y a
    obtain ⟨t,hx,hy,whole⟩ := joint x y a
    exact ⟨t,hx,hy,whole b hb,whole c hc⟩
  have keeps : (Feedback.Pairwise.residual s).2 = s.2 :=
    Feedback.Pairwise.twoPins_singleton_residual valid pairs (singleton_bank m) (frame m)
  have count : (Feedback.Pairwise.residual s).2.length = 2*m*m := by rw [keeps]; exact bank_count m
  have noSmall : ¬ (Feedback.Pairwise.residual s).2.length ≤ 2 := by rw [count]; exact Nat.not_le.mpr (count_large large)
  have yes : (Feedback.Pairwise.residual s).1.eval (fun _ => false) = true :=
    Feedback.Pairwise.twoPins_train_taut valid pairs (frame m) _
  change Feedback.Pairwise.finishPair cap s = none
  rw [Feedback.Pairwise.finishPair,ite_eq_right noSmall]
  have large' : cap < (Feedback.Pairwise.residual s).2.length := count.symm ▸ tooMany
  exact finish_big (solve_frame _ (Feedback.Pairwise.residual_checked valid) _ yes) large'

theorem exact_single_declines {m cap : Nat} (tooMany : cap < 2*m*m) : Elimination.attempt cap (raw m) = none := by
  let s := prepare (raw m)
  have no : Elimination.pick s = none := by
    apply List.find?_eq_none.mpr
    intro b hb
    obtain ⟨r,rfl,dist⟩ := singleton_bank m b hb
    have base : s.1 = [] := congrArg Prod.fst (start m)
    simp [base,distinct_singleton_declines r dist.1 dist.2.1 dist.2.2]
  have fixed : Elimination.step s = s := by simp [Elimination.step,no]
  unfold Elimination.attempt Elimination.close
  change finish cap (Elimination.step^[s.2.length] s) = none
  rw [Function.iterate_fixed fixed]
  exact finish_big (solve_frame _ (load_checked _) _ (frame m (fun _ => false))) ((bank_count m).symm ▸ tooMany)

private theorem single_boundary_scope {m : Nat} (nonzero : 0 < m) {b : Block}
    (hb : b ∈ (prepare (raw m)).2) : names b ⊆ (Boundary.layout (prepare (raw m)) b).1.2 := by
  let s := prepare (raw m)
  intro v hv
  have seen : v ∈ bankNames (bank m) := List.mem_flatMap.mpr ⟨b,by simpa only [start] using hb,hv⟩
  have bound : ([b] : List Block).length < 2*m := by simp only [List.length_singleton]; omega
  have kept := full_scope (take := [b]) bound seen
  have read : v ∈ bankNames (Boundary.layout s b).2.2 := by
    obtain ⟨c,hc,scope⟩ := List.mem_flatMap.mp kept
    obtain ⟨inBank,off⟩ := List.mem_filter.mp hc
    have ne : c ≠ b := by intro eq; subst c; simp at off
    have used : c ∈ s.2 := by simpa only [s,start] using inBank
    exact List.mem_flatMap.mpr ⟨c,List.mem_filter.mpr ⟨used,by simp [ne]⟩,scope⟩
  have variant : v ∈ b.1.vars ∨ v ∈ b.2.vars := by simpa [names,CNF.mem_distinctVars,CNF.vars] using hv
  exact (Boundary.layout_shared s b).mpr ⟨Or.inr variant,read⟩

theorem two_name_declines {m cap : Nat} (positive : 0 < m) (tooMany : cap < 2*m*m) :
    Boundary.attempt cap (raw m) = none := by
  let s := prepare (raw m)
  have no : Boundary.pick s = none := by
    apply List.find?_eq_none.mpr
    intro b hb
    have covered := single_boundary_scope positive hb
    change b ∈ (prepare (raw m)).2 at hb
    rw [start] at hb
    obtain ⟨⟨i,j,p⟩,_,rfl⟩ := List.mem_map.mp hb
    obtain ⟨xy,xz,yz⟩ := distinct_names i j
    have nd : ([leftName i,rightName j,0] : List Nat).Nodup := by simp [xy,xz,yz]
    have all : ([leftName i,rightName j,0] : List Nat) ⊆ (Boundary.layout s (block (i,j,p))).1.2 :=
      fun v hv => covered ((block_names i j p v).mpr (by simpa using hv))
    have width := nd.length_le_of_subset all
    have notEnough : ¬ (Boundary.layout s (block (i,j,p))).1.2.length ≤ 2 := by
      simp only [List.length_cons,List.length_nil] at width
      omega
    intro yes
    exact notEnough (of_decide_eq_true yes)
  have fixed : Boundary.step s = s := by simp [Boundary.step,no]
  unfold Boundary.attempt Boundary.close
  change finish cap (Boundary.step^[s.2.length] s) = none
  rw [Function.iterate_fixed fixed]
  exact finish_big (solve_frame _ (load_checked _) _ (frame m (fun _ => false))) ((bank_count m).symm ▸ tooMany)

private theorem wide_offer_fails {s : State} {r : Row} (base : s.1 = []) (dist : Feedback.ThreeDistinct r)
    (covered : names (blockFor [r] r.2.1) ⊆ (Boundary.layout s (blockFor [r] r.2.1)).1.2) :
    Wide.offer s (blockFor [r] r.2.1) = none := by
  let b := blockFor [r] r.2.1
  have empty : (Boundary.layout s b).1.1.1 = [] := by
    change (split s.1 _).1 = []
    rw [base]
    rfl
  have cut : (Boundary.layout s b).1 = (([],b),(Boundary.layout s b).1.2) := by
    change (((Boundary.layout s b).1.1.1,b),_) = _
    rw [empty]
    rfl
  have denied := Wide.Examples.full_scope_singleton_is_nonbinary dist covered
  change (Wide.inspect (Boundary.layout s b).1).map _ = Option.none
  rw [cut,denied]
  rfl

set_option maxHeartbeats 1000000 in
theorem wide_single_declines {m cap : Nat} (positive : 0 < m) (tooMany : cap < 2*m*m) :
    Wide.attempt cap (raw m) = none := by
  let s := prepare (raw m)
  have no : Wide.pick s = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro b hb
    have covered := single_boundary_scope positive hb
    obtain ⟨r,rfl,dist⟩ := singleton_bank m b hb
    exact wide_offer_fails (congrArg Prod.fst (start m)) dist covered
  have fixed : Wide.step s = s := by simp [Wide.step,no]
  have normalized : Wide.normalize s = s := by
    change Wide.normalize (prepare (raw m)) = prepare (raw m)
    rw [start]
    rfl
  unfold Wide.attempt Wide.close
  change finish cap (Wide.step^[s.2.length] (Wide.normalize s)) = none
  rw [normalized,Function.iterate_fixed fixed]
  exact finish_big (solve_frame _ (load_checked _) _ (frame m (fun _ => false))) ((bank_count m).symm ▸ tooMany)

theorem one_control_declines {m : Nat} (positive : 0 < m) : Context.attempt (raw m) = none := by
  let f := Context.oneGroup (legalize (raw m))
  let a (v : Nat) : Bool := v == rightName 0
  let r : Row := (triple (0,0,true),(0,false))
  let q : Row := (triple (0,0,false),(0,false))
  have legal : legalize (raw m) = raw m := DistinctPrefix.legalize_literals _
  have hr : r ∈ f := by
    rw [show f = Context.oneGroup (legalize (raw m)) from rfl,legal,raw,DistinctPrefix.one_group_literals]
    exact List.mem_map_of_mem (List.mem_map_of_mem ((coordinates_mem m 0 0 true).mpr ⟨positive,positive⟩))
  have hq : q ∈ f := by
    rw [show f = Context.oneGroup (legalize (raw m)) from rfl,legal,raw,DistinctPrefix.one_group_literals]
    exact List.mem_map_of_mem (List.mem_map_of_mem ((coordinates_mem m 0 0 false).mpr ⟨positive,positive⟩))
  have base : Context.binary f = [] := by
    change Context.binary (Context.oneGroup (legalize (raw m))) = []
    rw [legal]
    exact DistinctPrefix.one_group_binary _ (genuine_rows m)
  have opposes : Context.safeIn (Context.binary f) f = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have safe := (Context.safeIn_exact (Context.binary_width f) f).mp yes a (by rw [base]; rfl)
    exact safe r hr q hq rfl (by decide +kernel) (by decide +kernel)
  change Context.decideUsing 1 f = none
  simp [Context.decideUsing,opposes]

theorem shared_controls_decline {m cap : Nat} (large : cap < 2*m*m) : Shared.decideCNF cap (raw m) = none := by
  have test := DistinctPrefix.within_iff_size ((coordinates m).map triple) (unique_prefix m) cap
  have rows : ((coordinates m).map triple).length = 2*m*m := by simpa [bank] using bank_size m
  have outside : within cap (attach (legalize (raw m))) = false := Bool.eq_false_of_not_eq_true fun yes =>
    (Nat.not_le.mpr large) (rows ▸ test.mp yes)
  simp [Shared.decideCNF,decideGrouped,outside]

theorem portfolio_none {m k cap : Nat} (large : 2 ≤ m) (batch : k < 2*m) (search : cap < 2*m*m) :
    Batch.decideCNF k cap (raw m) = none := by
  have nonzero : 0 < m := by omega
  simp only [Batch.decideCNF,small_attempt_none batch search,Option.orElse_none,
    Wide.decideCNF,wide_single_declines nonzero search,
    Boundary.decideCNF,two_name_declines nonzero search,
    Feedback.Pairwise.decideCNF,pairwise_declines large search,
    Feedback.decideCNF,feedback_declines search,
    Elimination.decideCNF,exact_single_declines search,
    Context.decideCNF,one_control_declines nonzero,shared_controls_decline search]

theorem no_fixed_portfolio (k cap : Nat) : ∃ f : CNF Nat, f ∈ ThreeSAT ∧ Batch.decideCNF k cap f = none := by
  let m := k+cap+2
  have large : 2 ≤ m := by dsimp [m]; omega
  have short : k < 2*m := by dsimp [m]; omega
  have bound : 2*m ≤ 2*m*m := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*m) (show 1 ≤ m by omega)
  exact ⟨raw m,satisfiable _,portfolio_none large short ((show cap < 2*m by dsimp [m]; omega).trans_le bound)⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch.Grid
