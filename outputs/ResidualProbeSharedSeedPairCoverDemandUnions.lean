import ResidualProbeSharedSeedPairCoverFrontierProbe
import ResidualProbeSharedSeedPairCoverPendantCreditEntry
import ResidualProbeSharedSeedPairCoverAdditiveFactors

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DemandUnions

open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (ports need inner demand allNeed LocalMin LocalCover score)
open CoverFrontier (Choices Choice Certified Compatible Saves PricedChoices)

abbrev Names := List Nat
abbrev States := List Names

def merge (xs a b : Names) : Names := xs.filter (fun x => a.contains x || b.contains x)

theorem merge_sublist (xs a b : Names) : (merge xs a b).Sublist xs := List.filter_sublist

theorem merge_union {xs a b : Names} (sa : a ⊆ xs) (sb : b ⊆ xs) :
    (merge xs a b).toFinset = a.toFinset ∪ b.toFinset := by
  ext x
  simp only [merge,List.mem_toFinset,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem,Finset.mem_union]
  exact ⟨And.right,fun h => ⟨h.elim (sa ·) (sb ·),h⟩⟩

def Canon (xs a : Names) : Prop := xs.filter a.contains = a

private theorem canonical_filter (xs : Names) (pick : Nat → Bool) : Canon xs (xs.filter pick) := by
  unfold Canon
  apply List.filter_congr
  intro x hx
  apply Bool.eq_iff_iff.mpr
  simp [hx]

theorem canonical_unique {xs a b : Names} (ca : Canon xs a) (cb : Canon xs b)
    (same : a.toFinset = b.toFinset) : a = b := by
  rw [← ca,← cb]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,← List.mem_toFinset,same]

def grow (xs : Names) (states : States) (pins : Names) : States :=
  (states ++ states.map (merge xs pins)).dedup

theorem grow_includes (xs pins : Names) (states : States) : states ⊆ grow xs states pins :=
  fun _ h => List.mem_dedup.mpr (List.mem_append_left _ h)

theorem grow_canonical {xs pins : Names} {states : States} {state : Names}
    (before : ∀ a ∈ states, Canon xs a) (h : state ∈ grow xs states pins) : Canon xs state := by
  rcases List.mem_append.mp (List.mem_dedup.mp h) with old | joined
  · exact before _ old
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp joined
    exact canonical_filter xs (fun x => pins.contains x || a.contains x)

theorem grow_size (xs pins : Names) (states : States) :
    (grow xs states pins).length ≤ 2 * states.length := by
  exact (List.dedup_sublist _).length_le.trans_eq (by simp [List.length_append]; omega)

private theorem count_grows (xs pins : Names) {states : States} (unique : states.Nodup) :
    states.length ≤ (grow xs states pins).length := by
  have sub : states.toFinset ⊆ (grow xs states pins).toFinset := fun _ h =>
    List.mem_toFinset.mpr (grow_includes xs pins states (List.mem_toFinset.mp h))
  simpa only [List.toFinset_card_of_nodup unique,
    show (grow xs states pins).Nodup from List.nodup_dedup _,
    List.toFinset_card_of_nodup (show (grow xs states pins).Nodup from List.nodup_dedup _)] using
    (Finset.card_le_card sub)

def full (xs : Names) (needs : States) : States :=
  needs.foldr (fun pins states => grow xs states pins) [[]]

theorem full_nodup (xs : Names) (needs : States) : (full xs needs).Nodup := by
  cases needs with
  | nil => simp [full]
  | cons p tail => exact List.nodup_dedup _

theorem full_canonical (xs : Names) (needs : States) : ∀ a ∈ full xs needs, Canon xs a := by
  induction needs with
  | nil =>
    intro a h
    have eq : a = [] := List.mem_singleton.mp h
    simp [eq,Canon]
  | cons pins tail ih =>
    intro a h
    exact grow_canonical ih h

private theorem full_sublist {xs : Names} {needs : States} {a : Names} (h : a ∈ full xs needs) :
    a.Sublist xs := (full_canonical xs needs a h) ▸ List.filter_sublist

inductive UnionMask : States → Finset Nat → Prop
  | nil : UnionMask [] ∅
  | skip {needs : States} {s : Finset Nat} (pins : Names) : UnionMask needs s → UnionMask (pins::needs) s
  | take {needs : States} {s : Finset Nat} (pins : Names) :
      UnionMask needs s → UnionMask (pins::needs) (pins.toFinset ∪ s)

theorem full_exact {xs : Names} {needs : States}
    (fit : ∀ p ∈ needs, p ⊆ xs) (s : Finset Nat) :
    (∃ a ∈ full xs needs, a.toFinset = s) ↔ UnionMask needs s := by
  induction needs generalizing s with
  | nil =>
    constructor
    · rintro ⟨a,h,rfl⟩
      have same : a = [] := List.mem_singleton.mp h
      subst a
      exact .nil
    · intro h
      cases h
      exact ⟨[],by simp [full],rfl⟩
  | cons p tail ih =>
    have tailFit : ∀ b ∈ tail, b ⊆ xs := fun b h => fit b (List.mem_cons_of_mem _ h)
    have here := fit p (List.mem_cons_self ..)
    constructor
    · rintro ⟨a,h,rfl⟩
      change a ∈ grow xs (full xs tail) p at h
      rcases List.mem_append.mp (List.mem_dedup.mp h) with kept | added
      · exact .skip p ((ih tailFit _).mp ⟨a,kept,rfl⟩)
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp added
        rw [merge_union here (full_sublist hb).subset]
        exact .take p ((ih tailFit _).mp ⟨b,hb,rfl⟩)
    · intro h
      cases h with
      | skip _ old =>
        obtain ⟨a,ha,rfl⟩ := (ih tailFit _).mpr old
        exact ⟨a,grow_includes xs p _ ha,rfl⟩
      | take _ old =>
        obtain ⟨a,ha,rfl⟩ := (ih tailFit _).mpr old
        exact ⟨merge xs p a,List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map_of_mem ha)),
          merge_union here (full_sublist ha).subset⟩

theorem chain_masks {xs : Names} {needs : States} {a : Names}
    (canonical : ∀ b ∈ needs, Canon xs b)
    (nested : ∀ b ∈ needs, ∀ c ∈ needs, b.toFinset ⊆ c.toFinset ∨ c.toFinset ⊆ b.toFinset)
    (present : a ∈ full xs needs) : a = [] ∨ a ∈ needs := by
  induction needs generalizing a with
  | nil => exact .inl (List.mem_singleton.mp present)
  | cons p tail ih =>
    have old b (h : b ∈ full xs tail) : b = [] ∨ b ∈ tail := ih
      (fun x hx => canonical x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy => nested x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) h
    have pIn : p ∈ p :: tail := List.mem_cons_self ..
    have formed : Canon xs p := canonical p pIn
    change a ∈ grow xs (full xs tail) p at present
    rcases List.mem_append.mp (List.mem_dedup.mp present) with passed | added
    · exact (old a passed).imp id (List.mem_cons_of_mem _)
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp added
      have pSub : p ⊆ xs := ((formed ▸ List.filter_sublist) : p.Sublist xs).subset
      have fin := merge_union pSub (full_sublist hb).subset
      have all := canonical_filter xs (fun x => p.contains x || b.contains x)
      change Canon xs (merge xs p b) at all
      rcases old b hb with rfl | remains
      · have eq := canonical_unique all formed (fin.trans (by simp))
        exact .inr (by rwa [eq])
      · have bIn := List.mem_cons_of_mem p remains
        rcases nested p pIn b bIn with le | ge
        · have eq := canonical_unique all (canonical b bIn) (fin.trans (Finset.union_eq_right.mpr le))
          exact .inr (by rw [eq]; exact bIn)
        · have eq := canonical_unique all formed (fin.trans (Finset.union_eq_left.mpr ge))
          exact .inr (by rw [eq]; exact pIn)

theorem chain_count {xs : Names} {needs : States}
    (canonical : ∀ b ∈ needs, Canon xs b)
    (nested : ∀ b ∈ needs, ∀ c ∈ needs, b.toFinset ⊆ c.toFinset ∨ c.toFinset ⊆ b.toFinset) :
    (full xs needs).length ≤ needs.length + 1 := by
  have subset : (full xs needs).toFinset ⊆ ([] :: needs).toFinset := by
    intro row h
    apply List.mem_toFinset.mpr
    exact List.mem_cons.mpr (chain_masks canonical nested (List.mem_toFinset.mp h))
  have sizes := (Finset.card_le_card subset).trans (List.toFinset_card_le ([] :: needs))
  simpa only [List.toFinset_card_of_nodup (full_nodup xs needs),List.length_cons] using sizes

private theorem union_of_rows {needs : States} {selected : Finset Names}
    (h : selected ⊆ needs.toFinset) : UnionMask needs (selected.biUnion List.toFinset) := by
  induction needs generalizing selected with
  | nil =>
    have eq : selected = ∅ := Finset.subset_empty.mp h
    rw [eq]
    exact .nil
  | cons p tail ih =>
    have inTail {x : Names} (hx : x ∈ selected) (ne : x ≠ p) : x ∈ tail.toFinset :=
      List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (h hx))).resolve_left ne)
    by_cases used : p ∈ selected
    · have inside : selected.erase p ⊆ tail.toFinset := fun _ hx =>
        inTail (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
      have same : (insert p (selected.erase p)).biUnion List.toFinset = selected.biUnion List.toFinset := by
        rw [Finset.insert_erase used]
      rw [← same,Finset.biUnion_insert]
      exact .take p (ih inside)
    · have inside : selected ⊆ tail.toFinset := fun _ hx =>
        inTail hx (fun e => used (e ▸ hx))
      exact .skip p (ih inside)

theorem independent_lower_bound {xs : Names} {needs : States}
    (fit : ∀ p ∈ needs, p ⊆ xs)
    (privateName : ∀ p ∈ needs, ∃ v ∈ p, ∀ r ∈ needs, r ≠ p → v ∉ r) :
    2 ^ needs.toFinset.card ≤ (full xs needs).length := by
  classical
  let joined (picked : Finset Names) := picked.biUnion List.toFinset
  let encode (picked : Finset Names) := xs.filter (fun x => decide (x ∈ joined picked))
  have identifies {picks : Finset Names} (inside : picks ⊆ needs.toFinset) :
      (encode picks).toFinset = joined picks := by
    ext x
    simp only [encode,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨r,hr,hx⟩ := Finset.mem_biUnion.mp h
    exact fit r (List.mem_toFinset.mp (inside hr)) (List.mem_toFinset.mp hx)
  have determines {a b : Finset Names} (scopeA : a ⊆ needs.toFinset) (scopeB : b ⊆ needs.toFinset)
      (same : joined a = joined b) : a ⊆ b := by
    intro row hrow
    obtain ⟨v,hv,unique⟩ := privateName row (List.mem_toFinset.mp (scopeA hrow))
    have present : v ∈ joined a := Finset.mem_biUnion.mpr ⟨row,hrow,List.mem_toFinset.mpr hv⟩
    rw [same] at present
    obtain ⟨r,hr,trace⟩ := Finset.mem_biUnion.mp present
    have eq : r = row := Classical.byContradiction
      (fun off => unique r (List.mem_toFinset.mp (scopeB hr)) off (List.mem_toFinset.mp trace))
    exact eq ▸ hr
  have bound := Finset.card_le_card_of_injOn
    (s := needs.toFinset.powerset) (t := (full xs needs).toFinset) encode
    (fun picks hp => by
      have inside := Finset.mem_powerset.mp (Finset.mem_coe.mp hp)
      obtain ⟨row,member,same⟩ := (full_exact fit (joined picks)).mpr (union_of_rows inside)
      have eq := canonical_unique (canonical_filter xs (fun x => decide (x ∈ joined picks)))
        (full_canonical xs needs row member) ((identifies inside).trans same.symm)
      change encode picks = row at eq
      rw [eq]
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr member))
    (fun a ha b hb same => by
      have left := Finset.mem_powerset.mp (Finset.mem_coe.mp ha)
      have right := Finset.mem_powerset.mp (Finset.mem_coe.mp hb)
      have eq := (identifies left).symm.trans ((congrArg List.toFinset same).trans (identifies right))
      exact Finset.Subset.antisymm (determines left right eq) (determines right left eq.symm))
  simpa only [Finset.card_powerset,List.toFinset_card_of_nodup (full_nodup xs needs)] using bound

def seed (xs : Names) : Option States := if 1 ≤ xs.length then some [[]] else none

def advance (xs pins : Names) (state : Option States) : Option States :=
  state.bind fun states =>
    let next := grow xs states pins
    if next.length ≤ xs.length then some next else none

def collect (xs : Names) (needs : States) : Option States :=
  needs.foldr (advance xs) (seed xs)

theorem collect_exact (xs : Names) (needs : States) :
    collect xs needs = if (full xs needs).length ≤ xs.length then some (full xs needs) else none := by
  induction needs with
  | nil => rfl
  | cons pins tail ih =>
    change advance xs pins (collect xs tail) =
      if (grow xs (full xs tail) pins).length ≤ xs.length then some (grow xs (full xs tail) pins) else none
    rw [ih]
    by_cases prior : (full xs tail).length ≤ xs.length
    · simp [prior,advance]
    · have next : ¬ (grow xs (full xs tail) pins).length ≤ xs.length := fun h =>
        prior ((count_grows xs pins (full_nodup xs tail)).trans h)
      simp [prior,next,advance]

theorem independent_refused {xs : Names} {needs : States}
    (fit : ∀ p ∈ needs, p ⊆ xs)
    (privateName : ∀ p ∈ needs, ∃ v ∈ p, ∀ r ∈ needs, r ≠ p → v ∉ r)
    (large : xs.length < 2 ^ needs.toFinset.card) : collect xs needs = none := by
  rw [collect_exact,ite_eq_right (Nat.not_le_of_gt (large.trans_le (independent_lower_bound fit privateName)))]

theorem collected {xs : Names} {needs states : States} (h : collect xs needs = some states) :
    states = full xs needs ∧ states.length ≤ xs.length := by
  rw [collect_exact] at h
  split at h
  next accepted =>
    obtain rfl := Option.some.inj h
    exact ⟨rfl,accepted⟩
  next => contradiction

def neighborhood (g : Edges) (xs : Names) : States := (ports g xs).map (need g xs)

private theorem demand_mask (g : Edges) (xs : Names) (outside : Finset Nat) :
    UnionMask (neighborhood g xs) (demand g xs outside) := by
  let ns := need g xs
  have chosen (ps : Names) :
      UnionMask (ps.map ns) ((ps.filter fun z => decide (z ∉ outside)).flatMap ns).toFinset := by
    induction ps with
    | nil => exact .nil
    | cons p tail ih =>
      by_cases out : p ∈ outside
      · simpa [out] using UnionMask.skip (ns p) ih
      · simpa [out,List.toFinset_append] using UnionMask.take (ns p) ih
  have same : (((ports g xs).filter fun z => decide (z ∉ outside)).flatMap ns).toFinset =
      demand g xs outside := by
    ext x
    simp only [List.mem_toFinset,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,
      ns,CoverPlateau.mem_need,CoverPlateau.mem_demand]
    tauto
  exact same ▸ chosen (ports g xs)

theorem demand_represented (g : Edges) (xs : Names) (outside : Finset Nat) :
    ∃ a ∈ full xs (neighborhood g xs), a.toFinset = demand g xs outside := by
  apply (full_exact (needs := neighborhood g xs) ?_ _).mpr (demand_mask g xs outside)
  intro p hp x hx
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
  exact (CoverPlateau.mem_need.mp hx).1

def quote (q : WeightedQuery) (xs : Names) (ps : RookNestedCut.Plan) (high : Nat)
    (pins : Names) : Choice :=
  (CoverFrontier.conflicts q.1.1 xs pins,high - PendantCredit.conditionedPrice ps q.1.2 pins)

def cheaperMasks (q : WeightedQuery) (xs : Names) (states : States) : States :=
  states.filter (· != allNeed q.1.1 xs)

def priced (q : WeightedQuery) (xs : Names) (states : States) (ps : RookNestedCut.Plan) : PricedChoices :=
  let high := PendantCredit.conditionedPrice ps q.1.2 (allNeed q.1.1 xs)
  (high,CoverFrontier.frontier ((cheaperMasks q xs states).map (quote q xs ps high)))

theorem priced_correct {q : WeightedQuery} {xs : Names} {states : States} {ps : RookNestedCut.Plan}
    (built : RookNestedCut.compile (inner q.1.1 xs) = some ps)
    (known : collect xs (neighborhood q.1.1 xs) = some states) :
    Certified q xs (priced q xs states ps).1 (priced q xs states ps).2 := by
  let high := (priced q xs states ps).1
  have worst : LocalMin q.1.1 q.1.2 xs (allNeed q.1.1 xs).toFinset high :=
    PendantCredit.local_price built (fun _ h => (CoverPlateau.mem_allNeed.mp h).1)
  have same := (collected known).1
  have every {p : Names} (h : p ∈ states) :
      LocalMin q.1.1 q.1.2 xs p.toFinset (PendantCredit.conditionedPrice ps q.1.2 p) :=
    PendantCredit.local_price built (full_sublist (same ▸ h)).subset
  intro outside d
  change Saves (CoverFrontier.frontier ((cheaperMasks q xs states).map (quote q xs ps high))) outside d ↔ _
  rw [CoverFrontier.frontier_exact]
  constructor
  · intro saving
    by_cases zero : d = 0
    · obtain ⟨s,hs,eq⟩ := worst.exists_cover
      refine ⟨s,CoverPlateau.localCover_shrink hs ?_,by omega⟩
      intro x hx
      obtain ⟨inside,z,hz,_,edge⟩ := CoverPlateau.mem_demand.mp hx
      exact List.mem_toFinset.mpr (CoverPlateau.mem_allNeed.mpr ⟨inside,z,hz,edge⟩)
    · obtain ⟨r,hr,compat,gain⟩ := saving.resolve_left zero
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      obtain ⟨s,hit,eq⟩ := (every (List.mem_filter.mp hp).1).exists_cover
      have fits := (CoverFrontier.conflicts_exact q.1.1 xs p outside).mp compat
      change d ≤ high - PendantCredit.conditionedPrice ps q.1.2 p at gain
      exact ⟨s,CoverPlateau.localCover_shrink hit fits,by omega⟩
  · rintro ⟨s,hit,bound⟩
    obtain ⟨p,hp,exactDemand⟩ := demand_represented q.1.1 xs outside
    have hp' : p ∈ states := same.symm ▸ hp
    have fitting : LocalCover q.1.1 xs p.toFinset s := exactDemand ▸ hit
    by_cases top : p = allNeed q.1.1 xs
    · have limit := worst.lower s (top ▸ fitting)
      exact .inl (by omega)
    · have listed : p ∈ cheaperMasks q xs states := List.mem_filter.mpr ⟨hp',by simp [top]⟩
      refine .inr ⟨quote q xs ps high p,List.mem_map.mpr ⟨p,listed,rfl⟩,
        (CoverFrontier.conflicts_exact q.1.1 xs p outside).mpr (exactDemand.symm ▸ Finset.Subset.rfl),?_⟩
      change d ≤ high - PendantCredit.conditionedPrice ps q.1.2 p
      have cheap := (every hp').lower s fitting
      omega

theorem priced_ports {q : WeightedQuery} {xs : Names} {states : States} {ps : RookNestedCut.Plan} {r : Choice}
    (found : r ∈ (priced q xs states ps).2) : r.1 ⊆ ports q.1.1 xs := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp (CoverFrontier.mem_frontier.mp found).1
  exact fun _ h => (CoverFrontier.mem_conflicts.mp h).1

def prepare (q : WeightedQuery) (xs : Names) : Option PricedChoices :=
  (collect xs (neighborhood q.1.1 xs)).bind fun states =>
    (RookNestedCut.compile (inner q.1.1 xs)).map (priced q xs states)

theorem prepare_exact {q : WeightedQuery} {xs : Names} {p : PricedChoices}
    (h : prepare q xs = some p) : Certified q xs p.1 p.2 ∧ ∀ r ∈ p.2, r.1 ⊆ ports q.1.1 xs := by
  cases listed : collect xs (neighborhood q.1.1 xs) with
  | none => simp [prepare,listed] at h
  | some states =>
    cases built : RookNestedCut.compile (inner q.1.1 xs) with
    | none => simp [prepare,listed,built] at h
    | some ps =>
      have eq : priced q xs states ps = p := by simpa [prepare,listed,built] using h
      subst p
      exact ⟨priced_correct built listed,fun _ hr => priced_ports hr⟩

def offer (q : WeightedQuery) (region : Names) : Option WeightedQuery :=
  let xs := region.dedup
  if CoverFrontier.contained xs (vertices q.1.1) then (prepare q xs).bind (CoverFrontier.emit q xs)
  else none

theorem emit_refines {q next : WeightedQuery} {xs : Names} {p : PricedChoices}
    (sent : CoverFrontier.emit q xs p = some next) (active : xs.toFinset ⊆ (vertices q.1.1).toFinset)
    (unique : xs.Nodup) (correct : Certified q xs p.1 p.2) (external : ∀ r ∈ p.2, r.1 ⊆ ports q.1.1 xs) :
    (weightedWithin q ↔ weightedWithin next) ∧
      (next = WeightedTwins.rejected ∨ (vertices next.1.1).toFinset.card < (vertices q.1.1).toFinset.card) := by
  let rs := CoverFrontier.label p.2 (CoverFrontier.nextName q.1.1)
  have proper : CoverFrontier.Proper q.1.1 xs rs := CoverFrontier.label_proper external
  have certificate : Certified q xs p.1 (rs.map Prod.snd) := by
    change Certified q xs p.1 ((CoverFrontier.label p.2 _).map Prod.snd)
    rw [CoverFrontier.label_choices]
    exact correct
  have budget := CoverFrontier.reduction_exact q proper certificate
  unfold CoverFrontier.emit at sent
  split at sent
  next shorter =>
    change some (if p.1 ≤ q.2+CoverFrontier.sumGains rs then CoverFrontier.rewrite q xs rs p.1
      else WeightedTwins.rejected) = some next at sent
    refine ⟨?_,?_⟩
    · rw [← Option.some.inj sent,budget,← CoverFrontier.total_eq (table := q.1.2) proper.unique]
      by_cases room : p.1 ≤ q.2 + CoverFrontier.total q.1.2 rs
      · simp [room,CoverFrontier.rewrite_eq q xs rs p.1 proper.unique]
      · simp [room,WeightedTwins.rejected_false]
    · rw [← Option.some.inj sent]
      by_cases room : p.1 ≤ q.2 + CoverFrontier.sumGains rs
      · apply Or.inr
        rw [ite_eq_left room]
        exact CoverFrontier.replacement_decreases proper active unique ((CoverFrontier.label_length ..).trans_lt shorter)
      · exact .inl (ite_eq_right room)
  next => contradiction

theorem offer_refines {q next : WeightedQuery} {region : Names} (h : offer q region = some next) :
    (weightedWithin q ↔ weightedWithin next) ∧
      (next = WeightedTwins.rejected ∨ (vertices next.1.1).toFinset.card < (vertices q.1.1).toFinset.card) := by
  let xs := region.dedup
  cases prepared : prepare q xs with
  | none => simp [offer,xs,prepared] at h
  | some p =>
    have got : (if CoverFrontier.contained xs (vertices q.1.1) then
        CoverFrontier.emit q xs p else none) = some next := by
      simpa only [offer,show prepare q region.dedup = some p from prepared,Option.bind_some] using h
    split at got
    next allowed =>
      obtain ⟨correct,external⟩ := prepare_exact prepared
      exact emit_refines got (CoverFrontier.contained_iff.mp allowed) (List.nodup_dedup _) correct external
    next => contradiction

theorem offer_exact {q next : WeightedQuery} {region : Names} (h : offer q region = some next) :
    weightedWithin q ↔ weightedWithin next := (offer_refines h).1

def candidates (g : Edges) (border : Names) : States :=
  CoverAdditive.parts g ((vertices g).filter (fun x => !border.contains x))

def atBoundary (q : WeightedQuery) (border : Names) : Option WeightedQuery :=
  (candidates q.1.1 border).findSome? (offer q)

def discover (width : Nat) (q : WeightedQuery) : Option WeightedQuery :=
  (CoverPlateau.regions width (vertices q.1.1)).findSome? (atBoundary q)

theorem discover_exact {width : Nat} {q next : WeightedQuery} (h : discover width q = some next) :
    weightedWithin q ↔ weightedWithin next := by
  obtain ⟨_,_,atBorder⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_,_,fromRegion⟩ := List.exists_of_findSome?_eq_some atBorder
  exact offer_exact fromRegion

theorem discover_available {width : Nat} {q next : WeightedQuery} {border region : Names}
    (valid : border ⊆ vertices q.1.1) (size : border.length ≤ width)
    (member : region ∈ candidates q.1.1 border) (ready : offer q region = some next) :
    (discover width q).isSome = true := by
  apply Option.isSome_iff_ne_none.mpr
  intro absent
  have noneHere : atBoundary q border = none :=
    List.findSome?_eq_none_iff.mp absent border (CoverPlateau.regions_complete valid size)
  have no : offer q region = none := List.findSome?_eq_none_iff.mp noneHere region member
  exact Option.some_ne_none _ (ready.symm.trans no)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DemandUnions
