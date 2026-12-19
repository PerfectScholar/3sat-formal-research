import ResidualProbeSharedSeedPairCoverComponentBandReservoir
import ResidualProbeSharedSeedPairCoverUnitGuardStallNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall

open TwinQuotient (WeightedQuery readWeight)
open DoubleCover.Tie.FixedPoint (Adjoins)
open ComplementJoin (complement totalCost)
open ComplementSeparator (input lobes cuts mem_cuts)
open ComplementSeparator.Repeated (pick pick_sound refinePart initial run)
open Function

set_option maxHeartbeats 1000000

theorem separator_declines {cap : Nat} {g : Edges} {bank : List Nat} (r : Reservoir cap g bank) :
    ComplementSeparator.discover cap g = none := by
  cases found : ComplementSeparator.discover cap g with
  | none => rfl
  | some data =>
    exfalso
    obtain ⟨candidate,pieces,large⟩ := ComplementSeparator.discover_sound found
    have small := no_small_complement_lobes r (mem_cuts.mp candidate).2.1
    rw [pieces] at large
    omega

theorem repeated_single_support {cap : Nat} {g : Edges} {bank : List Nat}
    (r : Reservoir cap g bank) : run cap (input g) = ([],[vertices g]) := by
  have noPick : pick cap (complement g) (vertices g) = none := by
    cases found : pick cap (complement g) (vertices g) with
    | none => rfl
    | some data =>
      exfalso
      obtain ⟨candidate,pieces,large⟩ := pick_sound found
      have small := no_small_complement_lobes r (mem_cuts.mp candidate).2.1
      change data.2 = lobes (input g) data.1 at pieces
      rw [pieces] at large
      omega
  have noSplit : refinePart cap (complement g) (vertices g) = none := by simp [refinePart,noPick]
  have first : ComplementSeparator.Repeated.step cap (complement g) (initial (input g)) = ([],[vertices g]) := by
    have unique : (vertices g).dedup = vertices g := List.dedup_eq_self.mpr (List.nodup_dedup _)
    simp [initial,input,unique,ComplementSeparator.Repeated.step,noSplit]
  have freeze : ComplementSeparator.Repeated.step cap (complement g) ([],[vertices g]) =
      ([],[vertices g]) := rfl
  have enough : 1 ≤ ComplementSeparator.Repeated.fuel cap (input g) := ComplementSeparator.tokens_pos _ _
  unfold run
  have count : ComplementSeparator.Repeated.fuel cap (input g) =
      (ComplementSeparator.Repeated.fuel cap (input g)-1)+1 := by omega
  rw [count,Function.iterate_succ_apply]
  change (ComplementSeparator.Repeated.step cap (complement g))^[ComplementSeparator.Repeated.fuel cap (input g)-1]
    (ComplementSeparator.Repeated.step cap (complement g) (initial (input g))) = _
  rw [first,Function.iterate_fixed freeze]

theorem local_price_declines {g weights : Edges} {a b : Nat}
    (left : RookInducedClaw.Occurs g a) (right : RookInducedClaw.Occurs g b)
    (apart : ∀ x ∈ RookInducedClaw.names a, ∀ y ∈ RookInducedClaw.names b, x ≠ y ∧ ¬ Adjoins g x y) :
    RookComponentPrice.localMinimum (g,weights) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro cut _
  unfold RookComponentPrice.quote
  dsimp only
  split
  · rename_i clique
    cases found : RookCliqueCut.prepare (Pivot.drop g cut) with
    | none => rfl
    | some layout =>
      have fit := RookCliqueCut.prepare_exact found
      rcases RookInducedClaw.cut_misses_arm clique apart with missed | missed
      · exact (RookInducedClaw.no_layout (left.drop missed) _ fit).elim
      · exact (RookInducedClaw.no_layout (right.drop missed) _ fit).elim
  · rfl

private theorem full_inner (g : Edges) : CoverPlateau.inner g (vertices g) = g := by
  unfold CoverPlateau.inner
  apply List.filter_eq_self.mpr
  intro e edge
  simp [(vertices_iff.mpr ⟨e,edge,.inl rfl⟩ : e.1 ∈ vertices g),
    (vertices_iff.mpr ⟨e,edge,.inr rfl⟩ : e.2 ∈ vertices g)]

theorem width_zero_declines {g : Edges} {a b : Nat}
    (connected : Components.split g = [g])
    (left : RookInducedClaw.Occurs g a) (right : RookInducedClaw.Occurs g b)
    (apart : ∀ x ∈ RookInducedClaw.names a, ∀ y ∈ RookInducedClaw.names b, x ≠ y ∧ ¬ Adjoins g x y)
    (weights : Edges) (budget : Nat) : Partial.discover 0 ((g,weights),budget) = none := by
  let q : WeightedQuery := ((g,weights),budget)
  have unique : (vertices g).dedup = vertices g := List.dedup_eq_self.mpr (List.nodup_dedup _)
  have noIsolates : CoverAdditive.isolated g (vertices g) = [] := by
    simp [CoverAdditive.isolated]
  have one : CoverAdditive.parts g (vertices g) = [vertices g] := by
    simp [CoverAdditive.parts,CoverAdditive.partition,full_inner,connected,noIsolates]
  have refused : Partial.offer q (vertices g) = none := by
    cases found : Partial.offer q (vertices g) with
    | none => rfl
    | some accepted =>
      obtain ⟨_,p,inPart,val,cert,_⟩ := (Partial.offer_available q (vertices g)).mp (Option.isSome_of_eq_some found)
      change p ∈ CoverAdditive.parts g (vertices g).dedup at inPart
      rw [unique,one] at inPart
      obtain rfl := List.mem_singleton.mp inPart
      unfold ProfitDemand.prepare at cert
      change (RookNestedCut.compile (CoverPlateau.inner g (vertices g))).bind _ = some val at cert
      rw [full_inner,RookInducedClaw.compile_none connected left right apart] at cert
      contradiction
  have missing : Partial.atBoundary q [] = none := by
    simpa [Partial.atBoundary,FactoredRewrite.pickRegion,q] using refused
  change Partial.discover 0 q = none
  simp [Partial.discover,CoverPlateau.regions,missing]

theorem catalog_unpriced {cap : Nat} {g weights : Edges} {bank : List Nat}
    (r : Reservoir cap g bank) (connected : Components.split g = [g])
    (localPrice : RookComponentPrice.localMinimum (g,weights) = none) :
    catalog cap (g,weights) = [(g,(0,totalCost ((g,weights),0)))] := by
  have noSum : RookComponentPrice.minimum (g,weights) = none := by
    simp [RookComponentPrice.minimum,connected,Components.sum_costs_cons,localPrice]
  let full := totalCost ((g,weights),0)
  have band : partBand (g,weights) full (vertices g) = (0,full) := by
    simp [partBand,full_inner,noSum,full,totalCost]
  have estimate_eq : estimate cap (g,weights) = (0,full) := by
    unfold estimate
    rw [localPrice]
    change merge ((run cap (input g)).2.map (partBand (g,weights) full)) full = _
    rw [repeated_single_support r]
    simp [merge,band,CoverPlateau.minFold]
  simp [catalog,connected,estimate_eq,full]

theorem unit_older_declines {g weights : Edges} {width b : Nat} (nonempty : g ≠ [])
    (enough : 3 ≤ b) (unit : ∀ x ∈ vertices g, readWeight weights x = 1)
    (noBoundary : Partial.discover width ((g,weights),b) = none) :
    AvoidingTriangle.portfolio width ((g,weights),b) = none := by
  let q : WeightedQuery := ((g,weights),b)
  have edge := UnitGuardStall.unit_edge_excluded_empty q (by dsimp [q]; omega) unit
  have tri := UnitGuardStall.unit_triangle_excluded_empty q enough unit
  have live : q ≠ WeightedTwins.rejected := by
    intro same
    have eq := congrArg Prod.snd same
    change b = 0 at eq
    omega
  have noForce := (Threshold.no_forced_iff_affordable q).mpr (fun x hx => by
    change readWeight weights x ≤ b
    rw [unit x hx]
    omega)
  have stopped : Threshold.step width q = none :=
    (Threshold.no_move_iff _ _).mpr (.inr ⟨noForce,noBoundary⟩)
  have threshold : Threshold.close width q = q :=
    Threshold.close_eq_at_stop (i := 0) (Nat.zero_le _) stopped
  have closure : Closure.close width q = q := by
    rw [Closure.close_eq]
    apply Function.iterate_fixed
    unfold Closure.tick Closure.step
    simp [noBoundary,live,q]
  have decline : Closure.finish q = none := by simp [Closure.finish,live,q,nonempty]
  have answers : Threshold.portfolio width q = none := by
    simp [Threshold.portfolio,Threshold.solve,threshold,Closure.solve,closure,decline]
  change AvoidingTriangle.portfolio width q = none
  simp [AvoidingTriangle.portfolio,AvoidingTriangle.forced,tri,
    AvoidingEdge.portfolio,AvoidingEdge.forced,edge,FixedPadding.neighborsOf,answers]

theorem base_declines {cap width : Nat} {bank : List Nat} {g weights : Edges} {b : Nat}
    (r : Reservoir cap g bank) (nonempty : g ≠ []) (below : b < totalCost ((g,weights),0))
    (unpriced : catalog cap (g,weights) = [(g,(0,totalCost ((g,weights),0)))])
    (earlier : AvoidingTriangle.portfolio width ((g,weights),b) = none) :
    ComponentBands.portfolio cap width ((g,weights),b) = none := by
  let q : WeightedQuery := ((g,weights),b)
  let full := totalCost ((g,weights),0)
  have initial : ComponentBands.plan cap q = none := by
    unfold ComponentBands.plan
    rw [show catalog cap q.1 = _ from unpriced]
    exact singleton_no_reduction (Nat.zero_le b) below
  have repeated : ComplementSeparator.Repeated.plan cap q = none := by
    unfold ComplementSeparator.Repeated.plan
    rw [repeated_single_support r]
    rfl
  have bridge : ComplementBridge.plan q = none := by
    have count : (ComplementBridge.blocks q.1.1).length ≤ 1 := bridge_blocks_small r
    have zero : ComplementBridge.bestSaving q (ComplementBridge.bridges (complement q.1.1)) = 0 := by
      rw [no_complement_bridges r]
      rfl
    change (if totalCost q - ComplementBridge.bestSaving q (ComplementBridge.bridges (complement q.1.1)) ≤ q.2
      then some [IndependentJoin.accepted]
      else ComplementJoin.planWith q (totalCost q) (ComplementBridge.blocks q.1.1)) = none
    have unaffordable : ¬ totalCost q ≤ q.2 := Nat.not_le_of_gt below
    rw [zero,Nat.sub_zero,ite_eq_right unaffordable]
    simp [ComplementJoin.planWith,count]
  have joined : ComplementJoin.plan q = none := by
    have count : (ComplementJoin.blocks q.1.1).length ≤ 1 := complement_blocks_small r
    simp [ComplementJoin.plan,ComplementJoin.planWith,count]
  have independent : IndependentJoin.reduce q = none := by
    have noSide : IndependentJoin.discover q.1.1 = none := no_independent_join r nonempty
    simp [IndependentJoin.reduce,noSide]
  change ComponentBands.portfolio cap width q = none
  simp [ComponentBands.portfolio,ComponentBands.solve,initial,
    ComplementSeparator.Repeated.portfolio,ComplementSeparator.Repeated.solve,repeated,
    ComplementSeparator.portfolio,ComplementSeparator.solve,ComplementSeparator.plan,separator_declines r,
    ComplementBridge.portfolio,ComplementBridge.solve,bridge,ComplementJoin.portfolio,ComplementJoin.solve,joined,
    IndependentJoin.portfolio,IndependentJoin.solve,independent,earlier,q]

theorem unit_structural_stall {cap width : Nat} {bank : List Nat} {g weights : Edges} {b : Nat}
    (r : Reservoir cap g bank) (connected : Components.split g = [g]) (nonempty : g ≠ [])
    (unpriced : RookComponentPrice.localMinimum (g,weights) = none)
    (unit : ∀ x ∈ vertices g, readWeight weights x = 1)
    (noBoundary : ∀ t, Partial.discover width ((g,weights),t) = none)
    (large : 9 ≤ totalCost ((g,weights),0)) (enough : 3 ≤ b) (within : b < totalCost ((g,weights),0)) :
    let full := totalCost ((g,weights),0)
    Combined.run cap width ((g,weights),b) = (some none,[(g,(0,full))]) ∧
      Combined.portfolio cap width ((g,weights),b) = none := by
  dsimp only
  let full := totalCost ((g,weights),0)
  let band : Band := (0,full)
  let oracle := ComponentBands.portfolio cap width
  have start := catalog_unpriced r connected unpriced
  have declines (t : Nat) (lo : 3 ≤ t) (hi : t < full) : oracle ((g,weights),t) = none :=
    base_declines r nonempty hi start (unit_older_declines nonempty lo unit (noBoundary t))
  have inside := Flanks.positions_inside (band := band) (by dsimp [band]; omega)
  have above : 3 ≤ (Flanks.positions band).1 := by
    simp only [band,Flanks.positions,gap,Nat.sub_zero,Nat.zero_add]
    omega
  have silent : Flanks.pick oracle (g,weights) b band = none := by
    cases found : Flanks.pick oracle (g,weights) b band with
    | none => rfl
    | some reply =>
      obtain ⟨t,v⟩ := reply
      obtain ⟨location,_,answer⟩ := Flanks.pick_reply found
      have no := location.elim (fun eq => declines t (eq ▸ above) (eq ▸ inside.2.1.trans_lt inside.2.2))
        (fun eq => declines t (eq ▸ above.trans inside.2.1) (eq ▸ inside.2.2))
      rw [no] at answer
      contradiction
  exact singleton_declines_after_refinement start (Nat.zero_le _) within (Nat.zero_le _) within
    (declines b enough within) (singleton_flanks_offers (Nat.zero_le b |>.trans_lt within) silent) silent

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall
