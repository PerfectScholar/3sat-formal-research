import ResidualProbeSharedSeedPairCoverFactoredRewriteLocal

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open CoverPlateau (LocalCover LocalMin demand score ports)
open CoverFrontier (NamedChoices Proper Certified names ids gadget retable sumGains)
open CoverAdditive (Separated)
open DemandUnions (Names)

abbrev Factor := Names × Nat × NamedChoices
abbrev Bundle := List Factor

def regions (fs : Bundle) : List Names := fs.map Prod.fst
def allRows (fs : Bundle) : NamedChoices := fs.flatMap (fun f => f.2.2)
def proxies (fs : Bundle) : Finset Nat := ids (allRows fs)
def graph (fs : Bundle) : Edges := fs.flatMap (fun f => gadget f.2.2)
def baseline (fs : Bundle) : Nat := (fs.map (fun f => f.2.1)).sum
def savingsMass (fs : Bundle) : Nat := (fs.map (fun f => sumGains f.2.2)).sum
def exterior (g : Edges) (xs : Names) : Finset Nat := (vertices g).toFinset \ xs.toFinset

theorem mem_proxies {fs : Bundle} {x : Nat} : x ∈ proxies fs ↔ ∃ f ∈ fs, x ∈ ids f.2.2 := by
  unfold proxies allRows
  simp only [CoverFrontier.mem_ids,List.mem_flatMap]
  constructor
  · rintro ⟨r,⟨f,hf,hr⟩,same⟩
    exact ⟨f,hf,r,hr,same⟩
  · rintro ⟨f,hf,r,hr,same⟩
    exact ⟨r,⟨f,hf,hr⟩,same⟩

theorem proxies_cons (f : Factor) (fs : Bundle) : proxies (f::fs) = ids f.2.2 ∪ proxies fs := by
  ext x
  simp only [mem_proxies,List.mem_cons,Finset.mem_union]
  constructor
  · rintro ⟨g,rfl | hg,h⟩
    · exact .inl h
    · exact .inr ⟨g,hg,h⟩
  · rintro (h | ⟨g,hg,h⟩)
    · exact ⟨f,.inl rfl,h⟩
    · exact ⟨g,.inr hg,h⟩

structure FactorSound (q : WeightedQuery) (active : Finset Nat) (f : Factor) : Prop where
  certified : Certified q f.1 f.2.1 (f.2.2.map Prod.snd)
  linked : ∀ r ∈ f.2.2, r.2.1 ⊆ ports q.1.1 f.1
  outside : ∀ r ∈ f.2.2, r.2.1.toFinset ⊆ active

structure BundleSound (q : WeightedQuery) (xs : Names) (fs : Bundle) : Prop where
  same : (regions fs).flatten.toFinset = xs.toFinset
  separated : (regions fs).Pairwise (Separated q.1.1)
  names_unique : (names (allRows fs)).Nodup
  fresh : Disjoint (vertices q.1.1).toFinset (proxies fs)
  factors : ∀ f ∈ fs, FactorSound q (exterior q.1.1 xs) f

private theorem bundle_supported {q : WeightedQuery} {active : Finset Nat} {fs : Bundle}
    (facts : ∀ f ∈ fs, FactorSound q active f) : Supported active (proxies fs) (graph fs) := by
  intro e he
  obtain ⟨f,hf,edge⟩ := List.mem_flatMap.mp he
  have frame := gadget_supported (facts f hf).outside e edge
  exact ⟨frame.1.imp_right (fun h => mem_proxies.mpr ⟨f,hf,h⟩),
    frame.2.imp_right (fun h => mem_proxies.mpr ⟨f,hf,h⟩)⟩

private theorem scores_agree {q : WeightedQuery} {tab : Edges} {rows : NamedChoices}
    (unique : (names rows).Nodup) (priced : ∀ r ∈ rows, readWeight tab r.1 = r.2.2)
    (s : Finset Nat) (inside : s ⊆ ids rows) :
    score tab s = score (retable q.1.2 rows) s := by
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨r,hr,rfl⟩ := CoverFrontier.mem_ids.mp (inside hx)
  exact (priced r hr).trans (CoverFrontier.read_named unique hr).symm

private theorem paired_costs {q : WeightedQuery} {active outside : Finset Nat} {tab : Edges} {fs : Bundle}
    (selects : outside ⊆ (vertices q.1.1).toFinset)
    (inGraph : active ⊆ (vertices q.1.1).toFinset)
    (separate : (regions fs).Pairwise (Separated q.1.1))
    (unique : (names (allRows fs)).Nodup)
    (fresh : Disjoint (vertices q.1.1).toFinset (proxies fs))
    (facts : ∀ f ∈ fs, FactorSound q active f)
    (priced : ∀ r ∈ allRows fs, readWeight tab r.1 = r.2.2) :
    ∃ original emitted,
      LocalMin q.1.1 q.1.2 (regions fs).flatten (demand q.1.1 (regions fs).flatten outside) original ∧
      ProxyMin (graph fs) tab (proxies fs) outside emitted ∧
      emitted + baseline fs = original + savingsMass fs := by
  induction fs with
  | nil =>
    have old : LocalMin q.1.1 q.1.2 [] (demand q.1.1 [] outside) 0 :=
      CoverAdditive.factorMin (parts := []) (cost := fun _ => 0) (by simp) (by simp)
    have small : ProxyMin [] tab ∅ outside 0 :=
      ⟨⟨∅,Finset.Subset.rfl,by simp [edgeCover],by simp [score]⟩,fun _ _ _ => Nat.zero_le _⟩
    exact ⟨0,0,old,small,rfl⟩
  | cons f tail ih =>
    have namesAppend : names (allRows (f :: tail)) = names f.2.2 ++ names (allRows tail) := by
      simp [names,allRows]
    rw [namesAppend] at unique
    obtain ⟨uniqHead,uniqTail,different⟩ := List.nodup_append.mp unique
    have separatedNames : Disjoint (ids f.2.2) (proxies tail) := by
      apply Finset.disjoint_left.mpr
      intro x here there
      exact different x (List.mem_toFinset.mp here) x (List.mem_toFinset.mp there) rfl
    rw [proxies_cons] at fresh
    change (f.1 :: regions tail).Pairwise (Separated q.1.1) at separate
    obtain ⟨headSeparated,tailSeparated⟩ := List.pairwise_cons.mp separate
    have headFact := facts f (List.mem_cons_self ..)
    have tailFacts : ∀ f ∈ tail, FactorSound q active f := fun a ha =>
      facts a (List.mem_cons_of_mem _ ha)
    have headPrices : ∀ r ∈ f.2.2, readWeight tab r.1 = r.2.2 :=
      fun r hr => priced r (List.mem_flatMap.mpr ⟨f,List.mem_cons_self ..,hr⟩)
    have tailPrices : ∀ r ∈ allRows tail, readWeight tab r.1 = r.2.2 := by
      intro r hr
      obtain ⟨s,hs,value⟩ := List.mem_flatMap.mp hr
      exact priced r (List.mem_flatMap.mpr ⟨s,List.mem_cons_of_mem _ hs,value⟩)
    obtain ⟨aTail,bTail,oldTail,newTail,tailEq⟩ := ih tailSeparated uniqTail
      (fresh.mono_right Finset.subset_union_right) tailFacts tailPrices
    have proper : Proper q.1.1 f.1 f.2.2 :=
      ⟨uniqHead,fun _ member here => Finset.disjoint_left.mp fresh (List.mem_toFinset.mpr here)
        (Finset.mem_union_left _ member),headFact.linked⟩
    obtain ⟨a,oldHead⟩ := local_min_exists q.1.1 q.1.2 f.1 outside
    obtain ⟨b,newHead,headEq⟩ := proxy_min selects proper headFact.certified oldHead
    have paidHead := newHead.retable_eq (scores_agree (q := q) uniqHead headPrices)
    have folded := proxy_append (fresh.mono_left inGraph) separatedNames
      (gadget_supported headFact.outside) (bundle_supported tailFacts) paidHead newTail
    refine ⟨a+aTail,b+bTail,?_,?_,?_⟩
    · exact CoverAdditive.local_append_min (CoverAdditive.separated_flatten headSeparated) oldHead oldTail
    · simpa only [graph,List.flatMap_cons,proxies_cons] using folded
    · change (b+bTail)+(f.2.1+baseline tail) = (a+aTail)+(sumGains f.2.2+savingsMass tail)
      omega

def rewrite (q : WeightedQuery) (xs : Names) (fs : Bundle) : WeightedQuery :=
  ((Pivot.drop q.1.1 xs ++ graph fs,retable q.1.2 (allRows fs)),q.2 + savingsMass fs - baseline fs)

theorem rewrite_exact {q : WeightedQuery} {xs : Names} {fs : Bundle} (h : BundleSound q xs fs) :
    weightedWithin q ↔ baseline fs ≤ q.2 + savingsMass fs ∧ weightedWithin (rewrite q xs fs) := by
  let active := (vertices q.1.1).toFinset
  let outerKeys := exterior q.1.1 xs
  let tab := retable q.1.2 (allRows fs)
  have subActive : outerKeys ⊆ active := Finset.sdiff_subset
  have priced : ∀ r ∈ allRows fs, readWeight tab r.1 = r.2.2 :=
    fun _ hr => CoverFrontier.read_named h.names_unique hr
  have evaluate (o : Finset Nat) (safe : o ⊆ outerKeys) :
      ∃ a b, LocalMin q.1.1 q.1.2 xs (demand q.1.1 xs o) a ∧
        ProxyMin (graph fs) tab (proxies fs) o b ∧ b + baseline fs = a + savingsMass fs := by
    obtain ⟨a,b,old,new,eq⟩ := paired_costs (safe.trans subActive) subActive h.separated
      h.names_unique h.fresh h.factors priced
    exact ⟨a,b,(CoverAdditive.localMin_congr h.same).mp old,new,eq⟩
  have exteriorSame (o : Finset Nat) (safe : o ⊆ outerKeys) : score tab o = score q.1.2 o :=
    Finset.sum_congr rfl (fun x hx => CoverFrontier.read_other (fun inKeys =>
      Finset.disjoint_left.mp h.fresh (subActive (safe hx)) inKeys))
  constructor
  · rintro ⟨s,covers,limit⟩
    let trim := s ∩ active
    let o := trim \ xs.toFinset
    have oldHit : edgeCover q.1.1 trim := by
      intro e he
      exact (covers e he).imp
        (fun hx => Finset.mem_inter.mpr ⟨hx,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)⟩)
        (fun hy => Finset.mem_inter.mpr ⟨hy,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩)⟩)
    have safe : o ⊆ outerKeys := fun _ h => Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2,(Finset.mem_sdiff.mp h).2⟩
    obtain ⟨a,b,original,emitted,eq⟩ := evaluate o safe
    obtain ⟨outer,localCover⟩ := CoverPlateau.original_split (xs := xs) oldHit
    have oldLower := original.lower _ localCover
    have oldSum : score q.1.2 o + score q.1.2 (trim ∩ xs.toFinset) = score q.1.2 trim := by
      have same : trim \ (trim ∩ xs.toFinset) = o := by
        ext x
        simp only [o,Finset.mem_inter,Finset.mem_sdiff]
        tauto
      have split := Finset.sum_sdiff (f := readWeight q.1.2)
        (Finset.inter_subset_left : trim ∩ xs.toFinset ⊆ trim)
      rw [same] at split
      exact split
    have finish : score q.1.2 trim ≤ q.2 := (Finset.sum_le_sum_of_subset Finset.inter_subset_left).trans limit
    obtain ⟨chosen,keys,links,price⟩ := emitted.exists_cover
    have separate : Disjoint o chosen := h.fresh.mono (safe.trans subActive) keys
    have newSum : score tab (o ∪ chosen) = score q.1.2 o + b := by
      rw [show score tab (o ∪ chosen) = score tab o + score tab chosen from Finset.sum_union separate,
        exteriorSame o safe,price]
    refine ⟨by omega,o ∪ chosen,?_,?_⟩
    · intro e he
      rcases List.mem_append.mp he with first | second
      · exact (outer e first).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
      · exact links e second
    · change score tab (o ∪ chosen) ≤ q.2 + savingsMass fs - baseline fs
      omega
  · rintro ⟨room,s,hit,limit⟩
    let o := (s ∩ active) \ xs.toFinset
    let chosen := s ∩ proxies fs
    have safe : o ⊆ outerKeys := fun _ h => Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2,(Finset.mem_sdiff.mp h).2⟩
    have outer : edgeCover (Pivot.drop q.1.1 xs) o := by
      intro e he
      obtain ⟨prior,offL,offR⟩ := Pivot.drop_iff.mp he
      have selected := hit e (List.mem_append_left _ he)
      exact selected.imp
        (fun x => Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨x,
          List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,prior,.inl rfl⟩)⟩,fun h => offL (List.mem_toFinset.mp h)⟩)
        (fun x => Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨x,
          List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,prior,.inr rfl⟩)⟩,fun h => offR (List.mem_toFinset.mp h)⟩)
    have newCover : edgeCover (graph fs) (o ∪ chosen) := by
      intro e he
      have support := bundle_supported h.factors e he
      have keep {x : Nat} (loc : x ∈ outerKeys ∨ x ∈ proxies fs) (hx : x ∈ s) : x ∈ o ∪ chosen :=
        loc.elim (fun a => Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_inter.mpr ⟨hx,(Finset.mem_sdiff.mp a).1⟩,(Finset.mem_sdiff.mp a).2⟩))
          (fun p => Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,p⟩))
      exact (hit e (List.mem_append_right _ he)).imp (keep support.1) (keep support.2)
    obtain ⟨a,b,old,emitted,eq⟩ := evaluate o safe
    have lower := emitted.lower chosen Finset.inter_subset_right newCover
    have apart : Disjoint o chosen := h.fresh.mono (safe.trans subActive) Finset.inter_subset_right
    have inside : o ∪ chosen ⊆ s :=
      Finset.union_subset (Finset.sdiff_subset.trans Finset.inter_subset_left) Finset.inter_subset_left
    have bounds : score q.1.2 o + score tab chosen ≤ score tab s := by
      rw [← exteriorSame o safe,← (show score tab (o ∪ chosen) = score tab o + score tab chosen
        from Finset.sum_union apart)]
      exact Finset.sum_le_sum_of_subset inside
    obtain ⟨original,localCover,cost⟩ := old.exists_cover
    have dis : Disjoint o original := Finset.disjoint_left.mpr fun x ho hx =>
      (Finset.mem_sdiff.mp ho).2 (localCover.1 hx)
    refine ⟨o ∪ original,CoverPlateau.original_join outer localCover,?_⟩
    change score tab s ≤ q.2 + savingsMass fs - baseline fs at limit
    change score q.1.2 (o ∪ original) ≤ q.2
    rw [show score q.1.2 (o ∪ original) = score q.1.2 o + score q.1.2 original from Finset.sum_union dis]
    omega

theorem rewrite_vertices {q : WeightedQuery} {xs : Names} {fs : Bundle} (h : BundleSound q xs fs) :
    (vertices (rewrite q xs fs).1.1).toFinset ⊆ exterior q.1.1 xs ∪ proxies fs := by
  have support := bundle_supported h.factors
  intro x hx
  obtain ⟨e,he,side⟩ := vertices_iff.mp (List.mem_toFinset.mp hx)
  change e ∈ Pivot.drop q.1.1 xs ++ graph fs at he
  rcases List.mem_append.mp he with outer | emitted
  · obtain ⟨old,offL,offR⟩ := Pivot.drop_iff.mp outer
    refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,old,side⟩),?_⟩)
    exact side.elim (fun eq => eq ▸ fun h => offL (List.mem_toFinset.mp h))
      (fun eq => eq ▸ fun h => offR (List.mem_toFinset.mp h))
  · exact Finset.mem_union.mpr (side.elim (· ▸ (support e emitted).1) (· ▸ (support e emitted).2))

theorem rewrite_smaller {q : WeightedQuery} {xs : Names} {fs : Bundle} (h : BundleSound q xs fs)
    (inside : xs ⊆ vertices q.1.1) (distinct : xs.Nodup) (shrinks : (allRows fs).length < xs.length) :
    (vertices (rewrite q xs fs).1.1).length < (vertices q.1.1).length := by
  have keep : xs.toFinset ⊆ (vertices q.1.1).toFinset :=
    fun _ hx => List.mem_toFinset.mpr (inside (List.mem_toFinset.mp hx))
  have count := (Finset.card_le_card (rewrite_vertices h)).trans (Finset.card_union_le _ _)
  have limit : (proxies fs).card ≤ (allRows fs).length :=
    (List.toFinset_card_le _).trans_eq (List.length_map ..)
  have oldCard : (vertices q.1.1).toFinset.card = (vertices q.1.1).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  have newCard : (vertices (rewrite q xs fs).1.1).toFinset.card = (vertices (rewrite q xs fs).1.1).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  have removed : (exterior q.1.1 xs).card = (vertices q.1.1).length - xs.length := by
    unfold exterior
    rw [Finset.card_sdiff_of_subset keep,List.toFinset_card_of_nodup distinct,oldCard]
  have enough := Finset.card_le_card keep
  rw [List.toFinset_card_of_nodup distinct,oldCard] at enough
  rw [newCard] at count
  omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite
