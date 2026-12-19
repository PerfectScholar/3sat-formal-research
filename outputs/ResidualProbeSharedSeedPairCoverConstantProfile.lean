import ResidualProbeSharedSeedPairCoverDemandUnions
import ResidualProbeSharedSeedPairPendantProfile

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.ConstantProfile

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open CoverPlateau (LocalMin demand allNeed inner score ports)
open CoverFrontier (Choice Choices Certified PricedChoices)
open DemandUnions (Names States)

theorem demand_le_joint (g : Edges) (xs : Names) (outside : Finset Nat) :
    demand g xs outside ⊆ (allNeed g xs).toFinset := by
  intro x hx
  obtain ⟨inside,u,hu,_,edge⟩ := CoverPlateau.mem_demand.mp hx
  exact List.mem_toFinset.mpr (CoverPlateau.mem_allNeed.mpr ⟨inside,u,hu,edge⟩)

theorem no_ports_selected (g : Edges) (xs : Names) : demand g xs ∅ = (allNeed g xs).toFinset := by
  ext x
  simp [CoverPlateau.mem_demand,CoverPlateau.mem_allNeed]

theorem all_ports_selected (g : Edges) (xs : Names) : demand g xs (ports g xs).toFinset = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨_,z,port,absent,_⟩ := CoverPlateau.mem_demand.mp hx
  exact absent (List.mem_toFinset.mpr port)

theorem demand_between {g weights : Edges} {xs : Names} {lo hi : Nat}
    (empty : LocalMin g weights xs ∅ lo) (joint : LocalMin g weights xs (allNeed g xs).toFinset hi) :
    ∀ outside, (∃ s, CoverPlateau.LocalCover g xs (demand g xs outside) s ∧ score weights s ≤ hi) ∧
      (∀ s, CoverPlateau.LocalCover g xs (demand g xs outside) s → lo ≤ score weights s) := by
  intro outside
  obtain ⟨pick,legal,cost⟩ := joint.exists_cover
  exact ⟨⟨pick,CoverPlateau.localCover_shrink legal (demand_le_joint g xs outside),Nat.le_of_eq cost⟩,
    fun s hit => empty.lower s (CoverPlateau.localCover_shrink hit (Finset.empty_subset _))⟩

theorem constant_profile_iff {g weights : Edges} {xs : Names} {lo hi : Nat}
    (empty : LocalMin g weights xs ∅ lo) (joint : LocalMin g weights xs (allNeed g xs).toFinset hi) :
    (∀ outside, LocalMin g weights xs (demand g xs outside) hi) ↔ lo = hi := by
  constructor
  · intro all
    have base := all (ports g xs).toFinset
    rw [all_ports_selected] at base
    exact Nat.le_antisymm (CoverPlateau.localMin_mono empty base Finset.Subset.rfl)
      (CoverPlateau.localMin_mono base empty Finset.Subset.rfl)
  · rintro rfl outside
    obtain ⟨⟨s,legal,upper⟩,lower⟩ := demand_between empty joint outside
    exact ⟨⟨s,legal,Nat.le_antisymm upper (lower s legal)⟩,lower⟩

theorem empty_menu {q : WeightedQuery} {xs : Names} {price : Nat}
    (constant : ∀ outside, LocalMin q.1.1 q.1.2 xs (demand q.1.1 xs outside) price) :
    Certified q xs price [] := by
  intro outside d
  constructor
  · rintro (rfl | ⟨r,hr,_,_⟩)
    · obtain ⟨s,hs,eq⟩ := (constant outside).exists_cover
      exact ⟨s,hs,by omega⟩
    · exact (List.not_mem_nil hr).elim
  · rintro ⟨s,hs,cost⟩
    have bound := (constant outside).lower s hs
    exact .inl (by omega)

def freeNames (weights : Edges) (xs : Names) : Names := xs.filter (fun x => readWeight weights x == 0)

theorem mem_free {weights : Edges} {xs : Names} {x : Nat} :
    x ∈ freeNames weights xs ↔ x ∈ xs ∧ readWeight weights x = 0 := by
  simp [freeNames]

def zeroTest (q : WeightedQuery) (xs : Names) : Bool :=
  let free := freeNames q.1.2 xs
  CoverFrontier.contained (allNeed q.1.1 xs) free && Pendant.hits (inner q.1.1 xs) free

theorem zero_joint_iff (q : WeightedQuery) (xs : Names) :
    zeroTest q xs = true ↔ LocalMin q.1.1 q.1.2 xs (allNeed q.1.1 xs).toFinset 0 := by
  let free := freeNames q.1.2 xs
  change (CoverFrontier.contained (allNeed q.1.1 xs) free && Pendant.hits (inner q.1.1 xs) free) = true ↔ _
  rw [Bool.and_eq_true,CoverFrontier.contained_iff,Pendant.hits_exact]
  constructor
  · rintro ⟨needIn,covers⟩
    have qualifies : free.toFinset ⊆ xs.toFinset := fun _ h =>
      List.mem_toFinset.mpr (mem_free.mp (List.mem_toFinset.mp h)).1
    have value : score q.1.2 free.toFinset = 0 :=
      Finset.sum_eq_zero (fun _ h => (mem_free.mp (List.mem_toFinset.mp h)).2)
    exact ⟨⟨free.toFinset,⟨qualifies,needIn,covers⟩,value⟩,fun _ _ => Nat.zero_le _⟩
  · intro joint
    obtain ⟨picks,legal,cost⟩ := joint.exists_cover
    have included : picks ⊆ free.toFinset := by
      intro x hx
      have le : readWeight q.1.2 x ≤ score q.1.2 picks :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
      exact List.mem_toFinset.mpr (mem_free.mpr ⟨List.mem_toFinset.mp (legal.1 hx),by omega⟩)
    exact ⟨legal.2.1.trans included,fun e he => (legal.2.2 e he).imp (fun h => included h) (fun h => included h)⟩

theorem zero_profile_iff (q : WeightedQuery) (xs : Names) :
    zeroTest q xs = true ↔ ∀ outside, LocalMin q.1.1 q.1.2 xs (demand q.1.1 xs outside) 0 := by
  rw [zero_joint_iff]
  constructor
  · intro joint outside
    obtain ⟨s,hs,cost⟩ := joint.exists_cover
    exact ⟨⟨s,CoverPlateau.localCover_shrink hs (demand_le_joint q.1.1 xs outside),cost⟩,fun _ _ => Nat.zero_le _⟩
  · intro all
    have h := all ∅
    rwa [no_ports_selected] at h

abbrev Ends := Nat × Nat

def endpoints (q : WeightedQuery) (xs : Names) (plan : RookNestedCut.Plan) : Ends :=
  (PendantCredit.conditionedPrice plan q.1.2 [],
    PendantCredit.conditionedPrice plan q.1.2 (allNeed q.1.1 xs))

theorem endpoints_exact {q : WeightedQuery} {xs : Names} {plan : RookNestedCut.Plan}
    (built : RookNestedCut.compile (inner q.1.1 xs) = some plan) :
    LocalMin q.1.1 q.1.2 xs ∅ (endpoints q xs plan).1 ∧
      LocalMin q.1.1 q.1.2 xs (allNeed q.1.1 xs).toFinset (endpoints q xs plan).2 := by
  have low := PendantCredit.local_price (weights := q.1.2) built (List.nil_subset xs)
  exact ⟨by simpa only [List.toFinset_nil,endpoints] using low,
    PendantCredit.local_price built (fun _ h => (CoverPlateau.mem_allNeed.mp h).1)⟩

def quoteCached (q : WeightedQuery) (xs : Names) (plan : RookNestedCut.Plan) (prices : Ends) (pins : Names) :
    Choice :=
  if pins.isEmpty then (CoverFrontier.conflicts q.1.1 xs [],prices.2-prices.1)
  else DemandUnions.quote q xs plan prices.2 pins

def priceCached (q : WeightedQuery) (xs : Names) (plan : RookNestedCut.Plan) (prices : Ends) (states : States) :
    PricedChoices :=
  (prices.2,CoverFrontier.frontier ((DemandUnions.cheaperMasks q xs states).map (quoteCached q xs plan prices)))

theorem priceCached_eq (q : WeightedQuery) (xs : Names) (plan : RookNestedCut.Plan) (states : States) :
    priceCached q xs plan (endpoints q xs plan) states = DemandUnions.priced q xs states plan := by
  unfold priceCached DemandUnions.priced
  congr 2
  apply List.map_congr_left
  intro pins _
  cases pins <;> rfl

def useEndpoints (q : WeightedQuery) (xs : Names) (plan : RookNestedCut.Plan) (prices : Ends) :
    Option PricedChoices :=
  if prices.1 == prices.2 then some (prices.2,[])
  else (DemandUnions.collect xs (DemandUnions.neighborhood q.1.1 xs)).map (priceCached q xs plan prices)

theorem useEndpoints_exact {q : WeightedQuery} {xs : Names} {plan : RookNestedCut.Plan} {p : PricedChoices}
    (compiled : RookNestedCut.compile (inner q.1.1 xs) = some plan)
    (answer : useEndpoints q xs plan (endpoints q xs plan) = some p) :
    Certified q xs p.1 p.2 ∧ ∀ r ∈ p.2, r.1 ⊆ ports q.1.1 xs := by
  let prices := endpoints q xs plan
  by_cases equal : prices.1 = prices.2
  · have eq : (prices.2,[]) = p := by simpa [useEndpoints,prices,show
        (endpoints q xs plan).1 = (endpoints q xs plan).2 from equal] using answer
    subst p
    obtain ⟨empty,joint⟩ := endpoints_exact compiled
    exact ⟨empty_menu ((constant_profile_iff empty joint).mpr equal),by simp⟩
  · cases found : DemandUnions.collect xs (DemandUnions.neighborhood q.1.1 xs) with
    | none => simp [useEndpoints,show
          (endpoints q xs plan).1 ≠ (endpoints q xs plan).2 from equal,found] at answer
    | some states =>
      have eq : DemandUnions.priced q xs states plan = p := by simpa [useEndpoints,prices,show
          (endpoints q xs plan).1 ≠ (endpoints q xs plan).2 from equal,found,priceCached_eq] using answer
      subst p
      exact ⟨DemandUnions.priced_correct compiled found,fun _ hr => DemandUnions.priced_ports hr⟩

def prepare (q : WeightedQuery) (xs : Names) : Option PricedChoices :=
  if zeroTest q xs then some (0,[])
  else (RookNestedCut.compile (inner q.1.1 xs)).bind (fun plan => useEndpoints q xs plan (endpoints q xs plan))

theorem prepare_exact {q : WeightedQuery} {xs : Names} {p : PricedChoices}
    (answer : prepare q xs = some p) : Certified q xs p.1 p.2 ∧ ∀ r ∈ p.2, r.1 ⊆ ports q.1.1 xs := by
  cases zero : zeroTest q xs with
  | true =>
    have eq : ((0,[]) : PricedChoices) = p := by simpa [prepare,zero] using answer
    subst p
    exact ⟨empty_menu ((zero_profile_iff q xs).mp zero),by simp⟩
  | false =>
    cases built : RookNestedCut.compile (inner q.1.1 xs) with
    | none => simp [prepare,zero,built] at answer
    | some plan => exact useEndpoints_exact built (by simpa [prepare,zero,built] using answer)

theorem prepare_nonconstant {q : WeightedQuery} {xs : Names} {plan : RookNestedCut.Plan}
    (zero : zeroTest q xs = false) (built : RookNestedCut.compile (inner q.1.1 xs) = some plan)
    (gap : (endpoints q xs plan).1 ≠ (endpoints q xs plan).2) :
    prepare q xs = DemandUnions.prepare q xs := by
  cases h : DemandUnions.collect xs (DemandUnions.neighborhood q.1.1 xs) <;>
    simp [prepare,DemandUnions.prepare,zero,built,useEndpoints,gap,h,priceCached_eq]

def offer (q : WeightedQuery) (region : Names) : Option WeightedQuery :=
  let xs := region.dedup
  if CoverFrontier.contained xs (vertices q.1.1) then (prepare q xs).bind (CoverFrontier.emit q xs)
  else none

theorem offer_refines {q next : WeightedQuery} {region : Names} (answer : offer q region = some next) :
    (weightedWithin q ↔ weightedWithin next) ∧
      (next = WeightedTwins.rejected ∨ (vertices next.1.1).toFinset.card < (vertices q.1.1).toFinset.card) := by
  let xs := region.dedup
  cases prepared : prepare q xs with
  | none => simp [offer,xs,prepared] at answer
  | some p =>
    have got : (if CoverFrontier.contained xs (vertices q.1.1) then
        CoverFrontier.emit q xs p else none) = some next := by
      simpa only [offer,show prepare q region.dedup = some p from prepared,Option.bind_some] using answer
    split at got
    next allowed =>
      obtain ⟨correct,external⟩ := prepare_exact prepared
      exact DemandUnions.emit_refines got (CoverFrontier.contained_iff.mp allowed) (List.nodup_dedup _) correct external
    next => contradiction

def atBoundary (q : WeightedQuery) (border : Names) : Option WeightedQuery :=
  (DemandUnions.candidates q.1.1 border).findSome? (offer q)

def discover (width : Nat) (q : WeightedQuery) : Option WeightedQuery :=
  (CoverPlateau.regions width (vertices q.1.1)).findSome? (atBoundary q)

theorem discover_exact {width : Nat} {q result : WeightedQuery} (h : discover width q = some result) :
    weightedWithin q ↔ weightedWithin result := by
  obtain ⟨_,_,atBorder⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_,_,fromRegion⟩ := List.exists_of_findSome?_eq_some atBorder
  exact (offer_refines fromRegion).1

theorem discover_available {width : Nat} {q next : WeightedQuery} {border region : Names}
    (valid : border ⊆ vertices q.1.1) (size : border.length ≤ width)
    (member : region ∈ DemandUnions.candidates q.1.1 border) (ready : offer q region = some next) :
    (discover width q).isSome = true := by
  apply Option.isSome_iff_ne_none.mpr
  intro absent
  have noneHere : atBoundary q border = none :=
    List.findSome?_eq_none_iff.mp absent border (CoverPlateau.regions_complete valid size)
  have noneOffer : offer q region = none := List.findSome?_eq_none_iff.mp noneHere region member
  exact Option.some_ne_none _ (ready.symm.trans noneOffer)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.ConstantProfile
