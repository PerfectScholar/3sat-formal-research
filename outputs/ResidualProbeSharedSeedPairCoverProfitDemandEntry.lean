import ResidualProbeSharedSeedPairCoverProfitDemand
import ResidualProbeSharedSeedPairCoverFreeProjectionEntry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.ProfitDemand

open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (LocalCover LocalMin allNeed demand inner ports score)
open CoverFrontier (Choice PricedChoices Certified Saves)
open DemandUnions (Names)

def value (q : WeightedQuery) (plan : RookNestedCut.Plan) (pins : Names) : Nat :=
  PendantCredit.conditionedPrice plan q.1.2 pins

theorem price_ordered {q : WeightedQuery} {xs : Names} {plan : RookNestedCut.Plan}
    (compiled : RookNestedCut.compile (inner q.1.1 xs) = some plan) :
    MonotonePrices xs (value q plan) := by
  intro a b ha hb sub
  exact CoverPlateau.localMin_mono (PendantCredit.local_price compiled ha)
    (PendantCredit.local_price compiled hb) sub

def savings (q : WeightedQuery) (xs : Names) (high : Nat) (rows : Table) : PricedChoices :=
  (high,CoverFrontier.frontier (rows.map (fun r => (CoverFrontier.conflicts q.1.1 xs r.1,high-r.2))))

theorem savings_ports {q : WeightedQuery} {xs : Names} {high : Nat} {rows : Table} {r : Choice}
    (h : r ∈ (savings q xs high rows).2) : r.1 ⊆ ports q.1.1 xs := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp (CoverFrontier.mem_frontier.mp h).1
  exact fun _ hr => (CoverFrontier.mem_conflicts.mp hr).1

private theorem forced_scope {q : WeightedQuery} {xs : Names} {pins : Names}
    (h : pins ∈ DemandUnions.full xs (DemandUnions.neighborhood q.1.1 xs)) : pins ⊆ xs := by
  have eq := DemandUnions.full_canonical _ _ _ h
  change xs.filter pins.contains = pins at eq
  exact eq ▸ (List.filter_sublist : (xs.filter pins.contains).Sublist xs).subset

theorem savings_certified {q : WeightedQuery} {xs : Names} {plan : RookNestedCut.Plan} {rows : Table}
    (compiled : RookNestedCut.compile (inner q.1.1 xs) = some plan)
    (cache : collect xs (DemandUnions.neighborhood q.1.1 xs) (value q plan)
      (value q plan (allNeed q.1.1 xs)) = some rows) :
    Certified q xs (value q plan (allNeed q.1.1 xs)) (savings q xs (value q plan (allNeed q.1.1 xs)) rows).2 := by
  let high := value q plan (allNeed q.1.1 xs)
  have joint : LocalMin q.1.1 q.1.2 xs (allNeed q.1.1 xs).toFinset high :=
    PendantCredit.local_price compiled (fun _ h => (CoverPlateau.mem_allNeed.mp h).1)
  have legal : ∀ n ∈ DemandUnions.neighborhood q.1.1 xs, n ⊆ xs := by
    intro n hn x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hn
    exact (CoverPlateau.mem_need.mp hx).1
  have known : Correct xs (DemandUnions.neighborhood q.1.1 xs) (value q plan) high rows := by
    rw [(collected cache).1]
    exact result_correct _ _ _ _ legal (price_ordered compiled)
  intro outside d
  change Saves (CoverFrontier.frontier (rows.map (fun r =>
    (CoverFrontier.conflicts q.1.1 xs r.1,high-r.2)))) outside d ↔ _
  rw [CoverFrontier.frontier_exact]
  constructor
  · rintro (rfl | ⟨s,hs,valid,gain⟩)
    · obtain ⟨t,cover,eq⟩ := joint.exists_cover
      exact ⟨t,CoverPlateau.localCover_shrink cover (ConstantProfile.demand_le_joint _ _ _),by omega⟩
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
      obtain ⟨pins,cost,profit⟩ := (known.2 _).mp hr
      have checked : LocalMin q.1.1 q.1.2 xs r.1.toFinset r.2 := cost.symm ▸
        (PendantCredit.local_price (weights := q.1.2) compiled (forced_scope pins))
      obtain ⟨s,hit,eq⟩ := checked.exists_cover
      have fits := (CoverFrontier.conflicts_exact q.1.1 xs r.1 outside).mp valid
      change d ≤ high - r.2 at gain
      exact ⟨s,CoverPlateau.localCover_shrink hit fits,by omega⟩
  · rintro ⟨s,hs,bound⟩
    by_cases zero : d = 0
    · exact .inl zero
    · obtain ⟨p,hp,demandEq⟩ := DemandUnions.demand_represented q.1.1 xs outside
      have localCost : LocalMin q.1.1 q.1.2 xs p.toFinset (value q plan p) :=
        PendantCredit.local_price compiled (forced_scope hp)
      have cost := localCost.lower s (demandEq ▸ hs)
      have profitable : value q plan p < high := by omega
      have kept : (p,value q plan p) ∈ rows := (known.2 _).mpr ⟨hp,rfl,profitable⟩
      refine .inr ⟨(CoverFrontier.conflicts q.1.1 xs p,high - value q plan p),
        List.mem_map.mpr ⟨_,kept,rfl⟩,
        (CoverFrontier.conflicts_exact q.1.1 xs p outside).mpr (demandEq.symm ▸ Finset.Subset.rfl),?_⟩
      change d ≤ high - value q plan p
      omega

def withPlan (q : WeightedQuery) (xs : Names) (plan : RookNestedCut.Plan) (high : Nat) : Option PricedChoices :=
  (collect xs (DemandUnions.neighborhood q.1.1 xs) (value q plan) high).map (savings q xs high)

def prepare (q : WeightedQuery) (xs : Names) : Option PricedChoices :=
  (RookNestedCut.compile (inner q.1.1 xs)).bind fun plan => withPlan q xs plan (value q plan (allNeed q.1.1 xs))

theorem prepare_exact {q : WeightedQuery} {xs : Names} {p : PricedChoices}
    (chosen : prepare q xs = some p) : Certified q xs p.1 p.2 ∧ ∀ r ∈ p.2, r.1 ⊆ ports q.1.1 xs := by
  cases built : RookNestedCut.compile (inner q.1.1 xs) with
  | none => simp [prepare,built] at chosen
  | some plan =>
    have eq : withPlan q xs plan (value q plan (allNeed q.1.1 xs)) = some p := by
      simpa [prepare,built] using chosen
    cases h : collect xs (DemandUnions.neighborhood q.1.1 xs) (value q plan)
        (value q plan (allNeed q.1.1 xs)) with
    | none => simp [withPlan,h] at eq
    | some rows =>
      have direct : savings q xs (value q plan (allNeed q.1.1 xs)) rows = p := by simpa [withPlan,h] using eq
      subst p
      exact ⟨savings_certified built h,fun _ r => savings_ports r⟩

def offerCore (q : WeightedQuery) (region : Names) : Option WeightedQuery :=
  let xs := region.dedup
  if CoverFrontier.contained xs (vertices q.1.1) then (prepare q xs).bind (CoverFrontier.emit q xs)
  else none

theorem offer_core_refines {q next : WeightedQuery} {region : Names} (h : offerCore q region = some next) :
    (weightedWithin q ↔ weightedWithin next) ∧
      (next = WeightedTwins.rejected ∨ (vertices next.1.1).toFinset.card < (vertices q.1.1).toFinset.card) := by
  let xs := region.dedup
  cases prepared : prepare q xs with
  | none => simp [offerCore,xs,prepared] at h
  | some p =>
    have got : (if CoverFrontier.contained xs (vertices q.1.1) then
        CoverFrontier.emit q xs p else none) = some next := by
      simpa only [offerCore,show prepare q region.dedup = some p from prepared,Option.bind_some] using h
    split at got
    next active =>
      obtain ⟨cert,ext⟩ := prepare_exact prepared
      exact DemandUnions.emit_refines got (CoverFrontier.contained_iff.mp active) (List.nodup_dedup _) cert ext
    next => contradiction

def offer (q : WeightedQuery) (region : Names) : Option WeightedQuery :=
  let pair := FreeProjection.project q region
  offerCore pair.1 pair.2

theorem offer_exact {q next : WeightedQuery} {region : Names} (h : offer q region = some next) :
    weightedWithin q ↔ weightedWithin next :=
  (FreeProjection.strip_exact q region).symm.trans (offer_core_refines h).1

def atBoundary (q : WeightedQuery) (border : Names) : Option WeightedQuery :=
  (DemandUnions.candidates q.1.1 border).findSome? (offerCore q)

def discoverCore (width : Nat) (q : WeightedQuery) : Option WeightedQuery :=
  (CoverPlateau.regions width (vertices q.1.1)).findSome? (atBoundary q)

def discover (width : Nat) (q : WeightedQuery) : Option WeightedQuery :=
  discoverCore width (FreeProjection.normalize q)

theorem discover_exact {width : Nat} {q next : WeightedQuery} (answer : discover width q = some next) :
    weightedWithin q ↔ weightedWithin next := by
  obtain ⟨_,_,cut⟩ := List.exists_of_findSome?_eq_some answer
  obtain ⟨_,_,region⟩ := List.exists_of_findSome?_eq_some cut
  exact (FreeProjection.normalize_exact q).symm.trans (offer_core_refines region).1

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.ProfitDemand
