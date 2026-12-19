import ResidualProbeSharedSeedPairCoverComponentBandHardGraph

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard

open DoubleCover.Tie.FixedPoint (Adjoins)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge (Arc Walk)
open TwinQuotient (WeightedQuery)

def remaining (g : Edges) (cut : List Nat) : List Nat :=
  (vertices g).filter (fun x => !cut.contains x)

theorem mem_remaining {g : Edges} {cut : List Nat} {x : Nat} :
    x ∈ remaining g cut ↔ x ∈ vertices g ∧ x ∉ cut := by simp [remaining]

private theorem fresh_interval {m k : Nat} {cut : List Nat} (small : cut.length < m) :
    ∃ x, k ≤ x ∧ x < k+m ∧ x ∉ cut := by
  by_contra no
  have inside : List.range' k m ⊆ cut := by
    intro x hx
    by_contra absent
    obtain ⟨low,high⟩ := List.mem_range'_1.mp hx
    exact no ⟨x,low,high,absent⟩
  have unique : (List.range' k m).Nodup := List.nodup_range'
  have bound := unique.length_le_of_subset inside
  rw [List.length_range'] at bound
  omega

theorem connected_after_cut {m : Nat} {g : Edges} {cut : List Nat} (small : cut.length < m) :
    let live := remaining (graph m g) cut
    let inside := CoverPlateau.inner (graph m g) live
    (∀ x, x ∈ vertices inside ↔ x ∈ live) ∧ Components.split inside = [inside] := by
  let live := remaining (graph m g) cut
  let inside := CoverPlateau.inner (graph m g) live
  have pos : 0 < m := by omega
  have hubs := hub_le_bank pos
  obtain ⟨a,_,aLeft',aStays⟩ := fresh_interval (k := 0) small
  have aLeft : a < m := by omega
  obtain ⟨b,bRight,bLow,bStays⟩ := fresh_interval (k := m) small
  have aLive : a ∈ live := mem_remaining.mpr ⟨(active_iff pos).mpr (.inl (by omega)),aStays⟩
  have bLive : b ∈ live := mem_remaining.mpr ⟨(active_iff pos).mpr (.inl (by omega)),bStays⟩
  have crossAB : (a,b) ∈ inside := CoverPlateau.mem_inner.mpr
    ⟨mem_graph.mpr (.inr (mem_cross.mpr ⟨aLeft,bRight,by omega⟩)),aLive,bLive⟩
  have joined {h x : Nat} (hLive : h ∈ live) (xLive : x ∈ live) (hub : h < 2*m) (notHub : 2*m ≤ x)
      (assignment : bankSize m ≤ x → x < 2*bankSize m → (h < m ↔ x < bankSize m+m)) :
      (h,x) ∈ inside := CoverPlateau.mem_inner.mpr
    ⟨hub_join pos hub notHub (mem_remaining.mp xLive).1 assignment,hLive,xLive⟩
  have reach (x : Nat) (xLive : x ∈ live) : x ∈ vertices inside ∧ Walk inside a x := by
    by_cases left : x < m
    · have last : (x,b) ∈ inside := CoverPlateau.mem_inner.mpr
        ⟨mem_graph.mpr (.inr (mem_cross.mpr ⟨left,bRight,by omega⟩)),xLive,bLive⟩
      exact ⟨vertices_iff.mpr ⟨(x,b),last,.inl rfl⟩,
        (Relation.ReflTransGen.single (.inl crossAB)).trans (.single (.inr last))⟩
    by_cases hub : x < 2*m
    · have last : (a,x) ∈ inside := CoverPlateau.mem_inner.mpr
        ⟨mem_graph.mpr (.inr (mem_cross.mpr ⟨aLeft,Nat.le_of_not_gt left,hub⟩)),aLive,xLive⟩
      exact ⟨vertices_iff.mpr ⟨(a,x),last,.inr rfl⟩,.single (.inl last)⟩
    by_cases mateRight : bankSize m ≤ x ∧ x < 2*bankSize m ∧ bankSize m+m ≤ x
    · have last := joined bLive xLive (by omega) (Nat.le_of_not_gt hub) (fun _ _ => by omega)
      exact ⟨vertices_iff.mpr ⟨(b,x),last,.inr rfl⟩,
        (Relation.ReflTransGen.single (.inl crossAB)).trans (.single (.inl last))⟩
    · have last := joined aLive xLive (by omega) (Nat.le_of_not_gt hub) (fun _ _ => by omega)
      exact ⟨vertices_iff.mpr ⟨(a,x),last,.inr rfl⟩,.single (.inl last)⟩
  have yes (x : Nat) (liveX : x ∈ vertices inside) : x ∈ live := by
    obtain ⟨row,edge,side⟩ := vertices_iff.mp liveX
    have ends := (CoverPlateau.mem_inner.mp edge).2
    exact side.elim (· ▸ ends.1) (· ▸ ends.2)
  exact ⟨fun x => ⟨yes x,fun hx => (reach x hx).1⟩,
    RookInducedClaw.split_one (reach a aLive).1 (fun x hx => (reach x (yes x hx)).2)⟩

theorem full_inner (g : Edges) : CoverPlateau.inner g (vertices g) = g := by
  unfold CoverPlateau.inner
  apply List.filter_eq_self.mpr
  intro e edge
  simp [(vertices_iff.mpr ⟨e,edge,.inl rfl⟩ : e.1 ∈ vertices g),
    (vertices_iff.mpr ⟨e,edge,.inr rfl⟩ : e.2 ∈ vertices g)]

theorem graph_connected {m : Nat} {g : Edges} (positive : 0 < m) :
    Components.split (graph m g) = [graph m g] := by
  have h := (connected_after_cut (m := m) (g := g) (cut := []) (by simpa using positive)).2
  simpa [remaining,full_inner] using h

theorem claws_after_cut {m : Nat} {g : Edges} {cut : List Nat} (small : cut.length < m) :
    let inside := CoverPlateau.inner (graph m g) (remaining (graph m g) cut)
    ∃ a b, RookInducedClaw.Occurs inside a ∧ RookInducedClaw.Occurs inside b ∧
      ∀ x ∈ RookInducedClaw.names a, ∀ y ∈ RookInducedClaw.names b, x ≠ y ∧ ¬ Adjoins inside x y := by
  let w := paddingWidth m
  let live := remaining (graph m g) cut
  let inside := CoverPlateau.inner (graph m g) live
  have pos : 0 < m := by omega
  have wide : cut.length ≤ w := by unfold w paddingWidth; omega
  obtain ⟨i,hi,j,hj,apart,iSafe,jSafe⟩ := FixedPadding.surviving_claws wide
  have retained {k : Nat} (hk : k < FixedPadding.armCount w)
      (notIn : ∀ x ∈ RookInducedClaw.names (FixedPadding.center w k), x ∉ cut) :
      RookInducedClaw.names (FixedPadding.center w k) ⊆ live := by
    intro x member
    have low := (FixedPadding.arm_scope hk member).2
    change x < bankSize m at low
    exact mem_remaining.mpr ⟨(active_iff pos).mpr (.inl (by omega)),notIn x member⟩
  have arm {k : Nat} (hk : k < FixedPadding.armCount w)
      (kept : RookInducedClaw.names (FixedPadding.center w k) ⊆ live) :
      RookInducedClaw.Occurs inside (FixedPadding.center w k) := by
    have original := FixedPadding.claw_inside (g := g) hk kept
    refine ⟨?_,?_⟩
    · intro e spoke
      obtain ⟨left,right⟩ := RookInducedClaw.edge_names spoke
      exact CoverPlateau.mem_inner.mpr ⟨arm_present pos hk spoke,kept left,kept right⟩
    · intro x hx y hy xOver yOver different link
      have xLow := (FixedPadding.arm_scope hk hx).1
      have yLow := (FixedPadding.arm_scope hk hy).1
      rw [hub_count pos] at xLow yLow
      have lifted : Adjoins (CoverPlateau.inner (FixedPadding.graph w g) live) x y := by
        rcases link with forward | reverse
        · have edge := CoverPlateau.mem_inner.mp forward
          exact .inl (CoverPlateau.mem_inner.mpr ⟨other_edges_original edge.1 xLow,edge.2⟩)
        · have edge := CoverPlateau.mem_inner.mp reverse
          exact .inr (CoverPlateau.mem_inner.mpr ⟨other_edges_original edge.1 yLow,edge.2⟩)
      exact original.siblings x hx y hy xOver yOver different lifted
  refine ⟨FixedPadding.center w i,FixedPadding.center w j,arm hi (retained hi iSafe),
    arm hj (retained hj jSafe),?_⟩
  intro x hx y hy
  obtain ⟨different,absent⟩ := FixedPadding.disjoint_claws (g := g) hi hj apart x hx y hy
  have xLow := (FixedPadding.arm_scope hi hx).1
  have yLow := (FixedPadding.arm_scope hj hy).1
  rw [hub_count pos] at xLow yLow
  exact ⟨different,fun h => absent
    (h.imp (fun e => other_edges_original (CoverPlateau.mem_inner.mp e).1 xLow)
      (fun e => other_edges_original (CoverPlateau.mem_inner.mp e).1 yLow))⟩

theorem local_price_none {m : Nat} {g weights : Edges} (positive : 0 < m) :
    RookComponentPrice.localMinimum (graph m g,weights) = none := by
  have claws : ∃ a b, RookInducedClaw.Occurs (graph m g) a ∧ RookInducedClaw.Occurs (graph m g) b ∧
      ∀ x ∈ RookInducedClaw.names a, ∀ y ∈ RookInducedClaw.names b, x ≠ y ∧ ¬ Adjoins (graph m g) x y := by
    simpa [remaining,full_inner] using claws_after_cut (m := m) (g := g) (cut := []) (by simpa using positive)
  obtain ⟨a,b,left,right,apart⟩ := claws
  exact local_price_declines left right apart

theorem no_boundary {width m : Nat} {g weights : Edges} {budget : Nat} (widthBound : width < m) :
    Partial.discover width ((graph m g,weights),budget) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro cut here
  have small : cut.length < m := (FixedPadding.boundary_candidate_length here).trans_lt widthBound
  let q : WeightedQuery := ((graph m g,weights),budget)
  let live := remaining (graph m g) cut
  let inside := CoverPlateau.inner (graph m g) live
  have unique : live.dedup = live := by
    apply List.dedup_eq_self.mpr
    exact (List.nodup_dedup _).filter _
  have invariant := connected_after_cut (g := g) small
  have keys : ∀ x, x ∈ vertices inside ↔ x ∈ live := invariant.1
  have one : Components.split inside = [inside] := invariant.2
  have noIsolates : CoverAdditive.isolated inside live = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x isolated
    obtain ⟨seen,absent⟩ := CoverAdditive.mem_isolated.mp isolated
    exact absent ((keys x).mpr seen)
  have parts : CoverAdditive.parts (graph m g) live = [vertices inside] := by
    change CoverAdditive.partition inside live = _
    simp [CoverAdditive.partition,one,noIsolates]
  have filterEq : CoverPlateau.inner (graph m g) (vertices inside) = inside := by
    change CoverPlateau.inner (graph m g) (vertices inside) = CoverPlateau.inner (graph m g) live
    have agree (x : Nat) : decide (x ∈ vertices inside) = decide (x ∈ live) := by
      by_cases present : x ∈ vertices inside
      · simp [present,(keys x).mp present]
      · simp [present,mt (keys x).mpr present]
    unfold CoverPlateau.inner
    apply List.filter_congr
    intro e _
    exact congrArg₂ (· && ·) (agree e.1) (agree e.2)
  obtain ⟨a,b,left,right,apart⟩ := claws_after_cut (g := g) small
  have unpriced := RookInducedClaw.compile_none one left right apart
  change Partial.offer q live = none
  cases found : Partial.offer q live with
  | none => rfl
  | some answer =>
    obtain ⟨_,p,member,price,quoted,_⟩ := (Partial.offer_available q live).mp (Option.isSome_of_eq_some found)
    change p ∈ CoverAdditive.parts (graph m g) live.dedup at member
    rw [unique,parts] at member
    obtain rfl := List.mem_singleton.mp member
    unfold ProfitDemand.prepare at quoted
    change (RookNestedCut.compile (CoverPlateau.inner (graph m g) (vertices inside))).bind _ = some price at quoted
    rw [filterEq,unpriced] at quoted
    contradiction

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard
