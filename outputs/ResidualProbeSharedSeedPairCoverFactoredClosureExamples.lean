import ResidualProbeSharedSeedPairCoverFactoredClosureNative
import ResidualProbeSharedSeedPairCoverRookInducedClaw

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.Examples

open Function
open TwinQuotient (WeightedQuery weightedWithin)

private def claw (c : Nat) : Edges := [(c,c+1),(c,c+2),(c,c+3)]
private def arm (c : Nat) : List Nat := [c,c+1,c+2,c+3]
private def tree : Edges := [(0,1),(0,5)] ++ claw 1 ++ claw 5
private def weights : Edges := [(0,1),(1,4),(2,1),(3,1),(4,1),(5,4),(6,1),(7,1),(8,1)]
def query (b : Nat) : WeightedQuery := ((tree,weights),b)
def reduced (b : Nat) : WeightedQuery := (([(9,0),(12,0)],[(9,1),(12,1)] ++ weights),b)

set_option maxRecDepth 12000
set_option maxHeartbeats 550000

private theorem no_claw_layout (c : Nat) (cs : RookLayout.Layout) :
    ¬ RookLayout.FitsLayout (claw c) cs :=
  RookInducedClaw.no_layout (RookInducedClaw.occurs_self c) cs

private theorem missed_arm {cut : List Nat} (h : RookCliqueCut.clique tree cut = true) :
    (∀ x ∈ arm 1, x ∉ cut) ∨ (∀ x ∈ arm 5, x ∉ cut) := by
  have separate : (arm 1).all (fun x => (arm 5).all
      (fun y => (x != y) && !CliqueRungs.edgeIn tree (x,y))) = true := by decide +kernel
  by_cases touched : ∃ x ∈ arm 1, x ∈ cut
  · obtain ⟨x,hx,inside⟩ := touched
    apply Or.inr
    intro y hy found
    have absent : x ≠ y ∧ ¬ ((x,y) ∈ tree ∨ (y,x) ∈ tree) := by
      simpa [CliqueRungs.edgeIn] using List.all_eq_true.mp (List.all_eq_true.mp separate x hx) y hy
    exact absent.2 (RookCliqueCut.clique_exact.mp h x inside y found absent.1)
  · exact .inl (fun x hx hit => touched ⟨x,hx,hit⟩)

private def outside (c : Nat) : List Nat := (vertices tree).filter (fun x => !(arm c).contains x)

private theorem exposed {cut : List Nat} {c : Nat} (view : Pivot.drop tree (outside c) = claw c)
    (untouched : ∀ x ∈ arm c, x ∉ cut) : Pivot.drop (Pivot.drop tree cut) (outside c) = claw c := by
  have commutes : Pivot.drop (Pivot.drop tree cut) (outside c) =
      Pivot.drop (Pivot.drop tree (outside c)) cut := by
    simp only [Pivot.drop,List.filter_filter]
    apply List.filter_congr
    intro e _
    exact Bool.and_comm ..
  rw [commutes,view]
  apply List.filter_eq_self.mpr
  intro e he
  have ends : e.1 ∈ arm c ∧ e.2 ∈ arm c := by
    simp [claw] at he
    rcases he with rfl | rfl | rfl <;> simp [arm]
  simp [untouched _ ends.1,untouched _ ends.2]

theorem no_full_rook_plan : RookNestedCut.compile tree = none := by
  have connected : Components.split tree = [tree] := by decide +kernel
  have one : RookNestedCut.compileOne tree = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro cut _
    unfold RookNestedCut.offer
    split
    next allowed =>
      cases ready : RookCliqueCut.prepare (Pivot.drop tree cut) with
      | none => rfl
      | some cells =>
        exfalso
        have fitting := RookCliqueCut.prepare_exact ready
        rcases missed_arm allowed with left | right
        · have survives := exposed (c := 1) (by decide +kernel) left
          exact no_claw_layout 1 _ (survives ▸ RookCliqueCut.clip_fits fitting (outside 1))
        · have survives := exposed (c := 5) (by decide +kernel) right
          exact no_claw_layout 5 _ (survives ▸ RookCliqueCut.clip_fits fitting (outside 5))
    next => rfl
  simp [RookNestedCut.compile,connected,one,RookNestedCut.pack]

private theorem decline_empty (b : Nat) : Partial.atBoundary (query b) [] = none := by
  let xs := vertices tree
  have proposed : FactoredRewrite.pickRegion (query b) [] = xs := by simp [FactoredRewrite.pickRegion,query,xs]
  have distinct : xs.dedup = xs := List.dedup_eq_self.mpr (List.nodup_dedup _)
  have entire : CoverAdditive.parts tree xs = [xs] := by decide +kernel
  have inner : CoverPlateau.inner tree xs = tree := by decide +kernel
  have unavailable : ProfitDemand.prepare (query b) xs = none := by
    simp [ProfitDemand.prepare,query,inner,no_full_rook_plan]
  have selected : Partial.select (query b) xs = [] := by
    change (CoverAdditive.parts tree xs).filterMap (Partial.selectPart (query b)) = []
    simp [entire,Partial.selectPart,unavailable]
  unfold Partial.atBoundary Partial.offer
  rw [proposed]
  dsimp only
  rw [distinct]
  simp [Partial.compile,selected]

private theorem uses_center {b : Nat} {out : WeightedQuery}
    (h : Partial.atBoundary (query b) [0] = some out) : step 1 (query b) = some (tidy out) := by
  have order : CoverPlateau.regions 1 (vertices tree) =
      [] :: [0] :: (CoverPlateau.regions 1 (vertices tree)).drop 2 := by decide +kernel
  have regular : query b ≠ WeightedTwins.rejected := fun eq =>
    (show tree ≠ [(0,0)] by decide) (congrArg (fun r : WeightedQuery => r.1.1) eq)
  unfold step
  rw [ite_eq_right regular]
  change ((CoverPlateau.regions 1 (vertices tree)).findSome? (Partial.atBoundary (query b))).map tidy = _
  nth_rw 1 [order]
  simp [decline_empty,h]

private theorem first_true : tick 1 (query 7) = reduced 1 := by
  have found : Partial.atBoundary (query 7) [0] = some (reduced 1) := by decide +kernel
  have canonical : tidy (reduced 1) = reduced 1 := by decide +kernel
  simp [tick,uses_center found,canonical]

theorem first_false_step : step 1 (query 6) = some (reduced 0) := by
  have found : Partial.atBoundary (query 6) [0] = some (reduced 0) := by decide +kernel
  have canonical : tidy (reduced 0) = reduced 0 := by decide +kernel
  rw [uses_center found,canonical]

private theorem first_false : tick 1 (query 6) = reduced 0 := by simp [tick,first_false_step]

theorem no_boundary_stalls : step 0 (query 7) = none ∧ close 0 (query 7) = query 7 := by
  have stuck : step 0 (query 7) = none := by
    simp [step,Partial.discover,CoverPlateau.regions,decline_empty]
  refine ⟨stuck,?_⟩
  rw [close_eq]
  exact iterate_fixed (by simp [tick,stuck]) _

theorem two_round_trace :
    let q := query 7
    let first := tick 1 q
    let second := tick 1 first
    (vertices q.1.1).length = 9 ∧ (vertices first.1.1).length = 3 ∧ first.2 = 1 ∧
      second.1.1 = [] ∧ second.2 = 0 ∧ step 1 second = none := by
  dsimp only
  rw [first_true]
  decide +kernel

private theorem fixed_after_two {q : WeightedQuery} (h : step 1 (tick 1 (tick 1 q)) = none)
    (enough : 2 ≤ fuel q) : close 1 q = tick 1 (tick 1 q) := by
  have keep : tick 1 (tick 1 (tick 1 q)) = tick 1 (tick 1 q) := by
    conv_lhs => rw [tick]
    simp [h]
  rw [close_eq,show fuel q = (fuel q - 2)+2 by omega,iterate_add_apply]
  change (tick 1)^[fuel q - 2] ((tick 1)^[2] q) = _
  have two : (tick 1)^[2] q = tick 1 (tick 1 q) := rfl
  rw [two]
  exact iterate_fixed keep _

private theorem closed_shapes :
    (close 1 (query 7)).1.1 = [] ∧ close 1 (query 6) = WeightedTwins.rejected := by
  have stopped : step 1 (tick 1 (tick 1 (query 7))) = none := two_round_trace.2.2.2.2.2
  have graphless : (tick 1 (tick 1 (query 7))).1.1 = [] := two_round_trace.2.2.2.1
  have bad : tick 1 (tick 1 (query 6)) = WeightedTwins.rejected := by rw [first_false]; decide +kernel
  have terminal : step 1 (tick 1 (tick 1 (query 6))) = none := by rw [bad]; simp [step]
  exact ⟨by rw [fixed_after_two stopped (by decide),graphless],
    (fixed_after_two terminal (by decide)).trans bad⟩

attribute [local irreducible] close

theorem terminal_answers : solve 1 (query 7) = some true ∧ solve 1 (query 6) = some false := by
  have regular : close 1 (query 7) ≠ WeightedTwins.rejected := by
    intro eq
    have edge : (close 1 (query 7)).1.1 = [(0,0)] := congrArg (fun q : WeightedQuery => q.1.1) eq
    have impossible : ([(0,0)] : Edges) = [] := edge.symm.trans closed_shapes.1
    cases impossible
  constructor
  · unfold solve finish
    rw [ite_eq_right regular,closed_shapes.1]
    rfl
  · unfold solve finish
    rw [closed_shapes.2]
    exact ite_eq_left rfl

theorem two_budgets_separated : weightedWithin (query 7) ∧ ¬ weightedWithin (query 6) := by
  exact ⟨(solve_exact terminal_answers.1).mp rfl,
    fun yes => Bool.noConfusion ((solve_exact terminal_answers.2).mpr yes)⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.Examples
