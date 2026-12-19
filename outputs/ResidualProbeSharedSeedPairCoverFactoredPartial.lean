import ResidualProbeSharedSeedPairCoverFactoredRewriteEntry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial

open TwinQuotient (WeightedQuery weightedWithin)
open DemandUnions (Names)
open FactoredRewrite (RawFactor Bundle BundleSound)

def selectPart (q : WeightedQuery) (xs : Names) : Option RawFactor :=
  (ProfitDemand.prepare q xs).bind fun price =>
    if price.2.length < xs.length then some (xs,price) else none

theorem selectPart_exact {q : WeightedQuery} {xs : Names} {p : RawFactor} :
    selectPart q xs = some p ↔
      p.1 = xs ∧ ProfitDemand.prepare q xs = some p.2 ∧ p.2.2.length < xs.length := by
  cases source : ProfitDemand.prepare q xs with
  | none => simp [selectPart,source]
  | some price =>
    by_cases smaller : price.2.length < xs.length
    · constructor
      · intro h
        have same : (xs,price) = p := by simpa [selectPart,source,smaller] using h
        subst p
        exact ⟨rfl,rfl,smaller⟩
      · rintro ⟨same,built,_⟩
        have result : p = (xs,price) := Prod.ext same (Option.some.inj built).symm
        simp [selectPart,source,smaller,result]
    · constructor
      · simp [selectPart,source,smaller]
      · rintro ⟨_,built,size⟩
        obtain rfl := Option.some.inj built
        exact (smaller size).elim

def select (q : WeightedQuery) (xs : Names) : List RawFactor :=
  (CoverAdditive.parts q.1.1 xs).filterMap (selectPart q)

theorem mem_select {q : WeightedQuery} {xs : Names} {p : RawFactor} :
    p ∈ select q xs ↔ p.1 ∈ CoverAdditive.parts q.1.1 xs ∧
      ProfitDemand.prepare q p.1 = some p.2 ∧ p.2.2.length < p.1.length := by
  rw [select,List.mem_filterMap]
  constructor
  · rintro ⟨part,whereFound,record⟩
    obtain ⟨same,price,smaller⟩ := selectPart_exact.mp record
    rw [← same] at whereFound price smaller
    exact ⟨whereFound,price,smaller⟩
  · intro h
    exact ⟨p.1,h.1,selectPart_exact.mpr ⟨rfl,h.2⟩⟩

private theorem selected_sublist (q : WeightedQuery) (blocks : List Names) :
    ((blocks.filterMap (selectPart q)).map Prod.fst).Sublist blocks := by
  induction blocks with
  | nil => exact .slnil
  | cons xs tail ih =>
    simp only [List.filterMap_cons]
    cases keep : selectPart q xs with
    | none => simpa [keep] using ih.cons xs
    | some p =>
      have same := (selectPart_exact.mp keep).1
      simpa [keep,same] using ih.cons_cons xs

theorem select_sublist (q : WeightedQuery) (xs : Names) :
    ((select q xs).map Prod.fst).Sublist (CoverAdditive.parts q.1.1 xs) :=
  selected_sublist q _

def compile (q : WeightedQuery) (xs : Names) : Names × Bundle :=
  let ps := select q xs
  ((ps.map Prod.fst).flatten,FactoredRewrite.annotate q ps)

theorem compile_sound (q : WeightedQuery) {xs : Names} (distinct : xs.Nodup) :
    BundleSound q (compile q xs).1 (compile q xs).2 :=
  FactoredRewrite.annotate_sound distinct (select_sublist q xs) rfl (fun _ h => (mem_select.mp h).2.1)

theorem removed_inside (q : WeightedQuery) (xs : Names) : (compile q xs).1 ⊆ xs := by
  intro x h
  obtain ⟨part,hp,member⟩ := List.mem_flatten.mp h
  have enclosed := List.mem_flatten.mpr ⟨part,(select_sublist q xs).subset hp,member⟩
  exact List.mem_toFinset.mp ((CoverAdditive.parts_cover q.1.1 xs) ▸ List.mem_toFinset.mpr enclosed)

theorem removed_nodup (q : WeightedQuery) {xs : Names} (distinct : xs.Nodup) :
    (compile q xs).1.Nodup := by
  let layout := select_sublist q xs
  have apart := (CoverAdditive.parts_separated distinct).sublist layout
  refine List.nodup_flatten.mpr ⟨fun p hp => CoverAdditive.parts_nodup (layout.subset hp),?_⟩
  exact apart.imp (fun h _ hx hy => Finset.disjoint_left.mp h.apart
    (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy))

private theorem sum_mono {ps : List RawFactor} {f g : RawFactor → Nat}
    (order : ∀ p ∈ ps, f p ≤ g p) : (ps.map f).sum ≤ (ps.map g).sum := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p tail ih =>
    exact Nat.add_le_add (order p (List.mem_cons_self ..)) (ih (fun a ha => order a (List.mem_cons_of_mem _ ha)))

private theorem strict_sum {ps : List RawFactor} (somePart : ps ≠ [])
    (smaller : ∀ p ∈ ps, p.2.2.length < p.1.length) :
    (ps.map (fun p => p.2.2.length)).sum < (ps.map (fun p => p.1.length)).sum := by
  cases ps with
  | nil => contradiction
  | cons p tail =>
    have one := smaller p (List.mem_cons_self ..)
    have rest := sum_mono (ps := tail) (fun a ha => Nat.le_of_lt (smaller a (List.mem_cons_of_mem _ ha)))
    exact Nat.add_lt_add_of_lt_of_le one rest

theorem compile_smaller (q : WeightedQuery) (xs : Names) (nonempty : (compile q xs).1 ≠ []) :
    (FactoredRewrite.allRows (compile q xs).2).length < (compile q xs).1.length := by
  have selected : select q xs ≠ [] := fun h => nonempty (by simp [compile,h])
  change (FactoredRewrite.allRows (FactoredRewrite.annotate q (select q xs))).length <
    ((select q xs).map Prod.fst).flatten.length
  rw [FactoredRewrite.annotate_row_count,List.length_flatten,List.map_map]
  exact strict_sum selected (fun _ h => (mem_select.mp h).2.2)

def offer (q : WeightedQuery) (region : Names) : Option WeightedQuery :=
  let xs := region.dedup
  if CoverFrontier.contained xs (vertices q.1.1) then
    let reduction := compile q xs
    if reduction.1.isEmpty then none else some (FactoredRewrite.emit q reduction.1 reduction.2)
  else none

theorem offer_refines {q next : WeightedQuery} {region : Names} (h : offer q region = some next) :
    (weightedWithin q ↔ weightedWithin next) ∧
      (next = WeightedTwins.rejected ∨ (vertices next.1.1).length < (vertices q.1.1).length) := by
  unfold offer at h
  dsimp only at h
  split at h
  next active =>
    split at h
    next => contradiction
    next nonempty =>
      rw [← Option.some.inj h]
      have distinct := List.nodup_dedup region
      have valid := compile_sound q distinct
      refine ⟨(FactoredRewrite.emit_exact valid).symm,?_⟩
      unfold FactoredRewrite.emit
      split
      next =>
        have present := (CoverFrontier.contained_iff (xs := region.dedup) (ys := vertices q.1.1)).mp active
        refine .inr (FactoredRewrite.rewrite_smaller valid ?_ (removed_nodup q distinct) ?_)
        · intro x hx
          exact List.mem_toFinset.mp (present (List.mem_toFinset.mpr (removed_inside q region.dedup hx)))
        · exact compile_smaller q region.dedup (fun empty => nonempty (by rw [empty]; rfl))
      next => exact .inl rfl
  next => contradiction

theorem offer_available (q : WeightedQuery) (region : Names) :
    (offer q region).isSome = true ↔
      CoverFrontier.contained region.dedup (vertices q.1.1) = true ∧
        ∃ p ∈ CoverAdditive.parts q.1.1 region.dedup,
          ∃ price, ProfitDemand.prepare q p = some price ∧ price.2.length < p.length := by
  unfold offer
  dsimp only
  by_cases active : CoverFrontier.contained region.dedup (vertices q.1.1) = true
  · simp only [active,ite_true,true_and]
    by_cases empty : (compile q region.dedup).1.isEmpty = true
    · rw [ite_eq_left empty]
      simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
      rintro ⟨p,hp,price,ready,short⟩
      have included : (p,price) ∈ select q region.dedup := mem_select.mpr ⟨hp,ready,short⟩
      have nonempty : p ≠ [] := fun e => by simp [e] at short
      have absent : (compile q region.dedup).1 = [] := List.isEmpty_iff.mp empty
      exact nonempty (List.flatten_eq_nil_iff.mp absent p (List.mem_map_of_mem included))
    · rw [ite_eq_right empty]
      simp only [Option.isSome_some,true_iff]
      cases picked : select q region.dedup with
      | nil => exact (empty (by simp [compile,picked])).elim
      | cons p tail =>
        have included : p ∈ select q region.dedup := picked ▸ List.mem_cons_self ..
        exact ⟨_,(mem_select.mp included).1,_,(mem_select.mp included).2⟩
  · simp [active]

theorem offer_covers_batched {q prior : WeightedQuery} {region : Names}
    (h : FactoredRewrite.offer q region = some prior) : ∃ next, offer q region = some next := by
  unfold FactoredRewrite.offer at h
  dsimp only at h
  split at h
  next active =>
    cases built : FactoredRewrite.compile q region.dedup with
    | none => simp [built] at h
    | some fs =>
      simp only [built,Option.bind_some] at h
      split at h
      next shorter =>
        obtain ⟨ps,rfl,layout,prices⟩ := FactoredRewrite.compiled_records built
        apply Option.isSome_iff_exists.mp
        refine (offer_available q region).mpr ⟨active,?_⟩
        by_contra missing
        have each : ∀ p ∈ ps, p.1.length ≤ p.2.2.length := by
          intro p hp
          apply Nat.le_of_not_gt
          intro strict
          apply missing
          have found := List.mem_map_of_mem (f := Prod.fst) hp
          rw [layout] at found
          exact ⟨p.1,found,p.2,prices p hp,strict⟩
        have owned : region.dedup.length ≤ (ps.map (fun p => p.1.length)).sum := calc
          _ = ((ps.map Prod.fst).flatten.toFinset).card := by
            rw [layout,CoverAdditive.parts_cover,List.toFinset_card_of_nodup (List.nodup_dedup _)]
          _ ≤ (ps.map Prod.fst).flatten.length := List.toFinset_card_le _
          _ = _ := by rw [List.length_flatten,List.map_map]; rfl
        rw [FactoredRewrite.annotate_row_count] at shorter
        exact (Nat.not_lt_of_ge (owned.trans (sum_mono each))) shorter
      next => contradiction
  next => contradiction

def atBoundary (q : WeightedQuery) (border : Names) : Option WeightedQuery :=
  offer q (FactoredRewrite.pickRegion q border)

def discover (width : Nat) (q : WeightedQuery) : Option WeightedQuery :=
  (CoverPlateau.regions width (vertices q.1.1)).findSome? (atBoundary q)

theorem discover_refines {q next : WeightedQuery} {width : Nat} (h : discover width q = some next) :
    (weightedWithin q ↔ weightedWithin next) ∧
      (next = WeightedTwins.rejected ∨ (vertices next.1.1).length < (vertices q.1.1).length) := by
  obtain ⟨_,_,picked⟩ := List.exists_of_findSome?_eq_some h
  exact offer_refines picked

theorem discover_covers_batched {q prior : WeightedQuery} {width : Nat}
    (h : FactoredRewrite.discover width q = some prior) : ∃ next, discover width q = some next := by
  obtain ⟨border,allowed,hs⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨next,picked⟩ := offer_covers_batched (show FactoredRewrite.offer q (FactoredRewrite.pickRegion q border) =
    some prior from hs)
  cases result : discover width q with
  | some answer => exact ⟨answer,rfl⟩
  | none =>
    have unusable := List.findSome?_eq_none_iff.mp result border allowed
    change offer q (FactoredRewrite.pickRegion q border) = none at unusable
    rw [picked] at unusable
    contradiction

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial
