import ResidualProbeSharedSeedPairCoverFactoredRewrite
import ResidualProbeSharedSeedPairCoverAdditiveFactors

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite

open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (ports)
open CoverFrontier (NamedChoices PricedChoices Certified names ids label nextName)
open DemandUnions (Names)

abbrev RawFactor := Names × PricedChoices

def pack (xs : List (Option RawFactor)) : Option (List RawFactor) :=
  if xs.any Option.isNone then none else some (xs.map (·.getD ([],0,[])))

private theorem pack_exists {xs : List (Option RawFactor)} {ps : List RawFactor} (h : pack xs = some ps) :
    ∀ v ∈ xs, ∃ p, v = some p := by
  unfold pack at h
  split at h
  next => contradiction
  next good =>
    intro v hv
    cases v with
    | some p => exact ⟨p,rfl⟩
    | none => exact (good (List.any_eq_true.mpr ⟨none,hv,rfl⟩)).elim

private theorem pack_payload {xs : List (Option RawFactor)} {ps : List RawFactor} (h : pack xs = some ps) :
    ps = xs.map (·.getD ([],0,[])) := by
  unfold pack at h
  split at h
  next => contradiction
  next => exact (Option.some.inj h).symm

def preparePart (q : WeightedQuery) (xs : Names) : Option RawFactor :=
  (ProfitDemand.prepare q xs).map (fun entry => (xs,entry))

def raw (q : WeightedQuery) (xs : Names) : Option (List RawFactor) :=
  pack ((CoverAdditive.parts q.1.1 xs).map (preparePart q))

private theorem raw_regions {q : WeightedQuery} {xs : Names} {ps : List RawFactor} (h : raw q xs = some ps) :
    ps.map Prod.fst = CoverAdditive.parts q.1.1 xs ∧
    ∀ p ∈ ps, ProfitDemand.prepare q p.1 = some p.2 := by
  let pieces := CoverAdditive.parts q.1.1 xs
  have h' : pack (pieces.map (preparePart q)) = some ps := h
  have every := pack_exists h'
  have payload := pack_payload h'
  constructor
  · calc
      ps.map Prod.fst = pieces.map (fun a => ((preparePart q a).getD ([],0,[])).1) := by
        rw [payload]
        simp only [List.map_map,Function.comp_def]
      _ = pieces.map id := by
        apply List.map_congr_left
        intro a ha
        obtain ⟨v,found⟩ := every (preparePart q a) (List.mem_map_of_mem ha)
        cases built : ProfitDemand.prepare q a with
        | none => simp [preparePart,built] at found
        | some out => simp [preparePart,built]
      _ = pieces := List.map_id _
  · intro p hp
    rw [payload] at hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨x,found⟩ := every (preparePart q a) (List.mem_map_of_mem ha)
    cases built : ProfitDemand.prepare q a with
    | none => simp [preparePart,built] at found
    | some v => simp [preparePart,built]

def stride (ps : List RawFactor) : Nat := (ps.map (fun p => p.2.2.length)).sum + 1

def named (base slots : Nat) (p : RawFactor × Nat) : Factor :=
  (p.1.1,p.1.2.1,label p.1.2.2 (base+slots*p.2))

def annotate (q : WeightedQuery) (ps : List RawFactor) : Bundle :=
  ps.zipIdx.map (named (nextName q.1.1) (stride ps))

private theorem named_interval {rs : CoverFrontier.Choices} {start x : Nat}
    (h : x ∈ names (label rs start)) : start ≤ x ∧ x < start + rs.length := by
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have index := (List.mem_zipIdx (show (p.1,p.2) ∈ rs.zipIdx from hp)).2.1
  change start+p.2 = x at eq
  omega

private theorem named_nodup (rs : CoverFrontier.Choices) (start : Nat) :
    (names (label rs start)).Nodup := by
  have indices := (List.nodup_zipIdx_map_snd rs).map
    (show Function.Injective (fun i : Nat => start+i) from fun _ _ h => Nat.add_left_cancel h)
  simpa only [names,label,List.map_map,Function.comp_def] using indices

theorem length_lt_stride {ps : List RawFactor} {p : RawFactor} (h : p ∈ ps) : p.2.2.length < stride ps := by
  have mass : p.2.2.length ≤ (ps.map (fun x => x.2.2.length)).sum := by
    induction ps with
    | nil => simp at h
    | cons a rest ih =>
      rcases List.mem_cons.mp h with rfl | remaining
      · simpa only [List.map_cons,List.sum_cons] using Nat.le_add_right ..
      · exact (ih remaining).trans (Nat.le_add_left ..)
  exact Nat.lt_succ_of_le mass

private theorem interval_disjoint {ps : List RawFactor} {a b : RawFactor × Nat} {base : Nat}
    (ha : a ∈ ps.zipIdx) (hb : b ∈ ps.zipIdx) (separate : a.2 ≠ b.2) :
    List.Disjoint (names (named base (stride ps) a).2.2) (names (named base (stride ps) b).2.2) := by
  intro x hx hy
  have aRoom := length_lt_stride (List.fst_mem_of_mem_zipIdx ha)
  have bRoom := length_lt_stride (List.fst_mem_of_mem_zipIdx hb)
  have left := named_interval (rs := a.1.2.2) (start := base+stride ps*a.2) hx
  have right := named_interval (rs := b.1.2.2) (start := base+stride ps*b.2) hy
  rcases lt_or_gt_of_ne separate with lt | gt
  · have index : a.2+1 ≤ b.2 := lt
    have ordered := Nat.mul_le_mul_left (stride ps) index
    rw [Nat.mul_add,Nat.mul_one] at ordered
    omega
  · have index : b.2+1 ≤ a.2 := gt
    have ordered := Nat.mul_le_mul_left (stride ps) index
    rw [Nat.mul_add,Nat.mul_one] at ordered
    omega

private theorem annotate_regions (q : WeightedQuery) (ps : List RawFactor) :
    regions (annotate q ps) = ps.map Prod.fst := by
  simpa only [regions,annotate,named,List.map_map,Function.comp_def] using
    congrArg (List.map (Prod.fst : RawFactor → Names)) (List.zipIdx_map_fst 0 ps)

theorem annotate_row_count (q : WeightedQuery) (ps : List RawFactor) :
    (allRows (annotate q ps)).length = (ps.map (fun p => p.2.2.length)).sum := by
  simp only [allRows,annotate,List.length_flatMap,named,label,List.length_map,List.length_zipIdx,
    List.map_map,Function.comp_def]
  exact congrArg List.sum (by
    simpa only [List.map_map,Function.comp_def] using
      congrArg (List.map (fun p : RawFactor => p.2.2.length)) (List.zipIdx_map_fst 0 ps))

private theorem annotate_unique (q : WeightedQuery) (ps : List RawFactor) :
    (names (allRows (annotate q ps))).Nodup := by
  simp only [names,allRows,annotate,List.map_flatMap,List.flatMap_map]
  apply List.nodup_flatMap.mpr
  refine ⟨fun p _ => named_nodup p.1.2.2 _,?_⟩
  have indices := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp (List.nodup_zipIdx_map_snd ps))
  have orderedIndices : ps.zipIdx.Pairwise (fun a b => a ∈ ps.zipIdx ∧ b ∈ ps.zipIdx ∧ a.2 ≠ b.2) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj lt =>
      ⟨List.getElem_mem hi,List.getElem_mem hj,List.pairwise_iff_getElem.mp indices i j hi hj lt⟩
  exact orderedIndices.imp (fun h => interval_disjoint h.1 h.2.1 h.2.2)

private theorem annotate_fresh (q : WeightedQuery) (ps : List RawFactor) :
    Disjoint (vertices q.1.1).toFinset (proxies (annotate q ps)) := by
  apply Finset.disjoint_left.mpr
  intro x active proxy
  obtain ⟨f,hf,hfX⟩ := mem_proxies.mp proxy
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hf
  have space := named_interval (rs := p.1.2.2) (start := nextName q.1.1+stride ps*p.2) (List.mem_toFinset.mp hfX)
  have old := CoverFrontier.nextName_gt (List.mem_toFinset.mp active)
  omega

private theorem port_outside_parts {g : Edges} {xs p : Names}
    (distinct : xs.Nodup) (member : p ∈ CoverAdditive.parts g xs) {x : Nat} (h : x ∈ ports g p) :
    x ∈ exterior g xs := by
  obtain ⟨notIn,a,aIn,attach⟩ := CoverPlateau.mem_ports.mp h
  have active : x ∈ (vertices g).toFinset := List.mem_toFinset.mpr (List.mem_filter.mp h).1
  refine Finset.mem_sdiff.mpr ⟨active,?_⟩
  intro xin
  have collect : x ∈ (CoverAdditive.parts g xs).flatten := List.mem_toFinset.mp
    ((CoverAdditive.parts_cover g xs).symm ▸ xin)
  obtain ⟨other,ho,xIn⟩ := List.mem_flatten.mp collect
  have pairwise := CoverAdditive.parts_separated (g := g) distinct
  have separated : p = other ∨ CoverAdditive.Separated g p other := by
    have relation : (CoverAdditive.parts g xs).Pairwise (fun a b => a = b ∨ CoverAdditive.Separated g a b) :=
      pairwise.imp Or.inr
    exact List.Pairwise.forall_of_forall_of_flip (fun _ _ => .inl rfl) relation
      (relation.imp (fun rel => rel.imp Eq.symm CoverAdditive.Separated.symm)) member ho
  exact separated.elim (fun eq => notIn (eq ▸ xIn)) (fun apart => apart.uncoupled _ aIn _ xIn attach.symm)

theorem annotate_sound {q : WeightedQuery} {xs removed : Names} {ps : List RawFactor}
    (unique : xs.Nodup) (layout : (ps.map Prod.fst).Sublist (CoverAdditive.parts q.1.1 xs))
    (keys : (ps.map Prod.fst).flatten.toFinset = removed.toFinset)
    (price : ∀ p ∈ ps, ProfitDemand.prepare q p.1 = some p.2) :
    BundleSound q removed (annotate q ps) := by
  refine ⟨?_,?_,annotate_unique q ps,annotate_fresh q ps,?_⟩
  · rw [annotate_regions,keys]
  · rw [annotate_regions]
    exact (CoverAdditive.parts_separated unique).sublist layout
  · intro f hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    have present : p.1 ∈ ps := List.fst_mem_of_mem_zipIdx hp
    have factorIn := layout.subset (List.mem_map_of_mem (f := Prod.fst) present)
    obtain ⟨cert,link⟩ := ProfitDemand.prepare_exact (price _ present)
    have same : ((named (nextName q.1.1) (stride ps) p).2.2.map Prod.snd) = p.1.2.2 :=
      CoverFrontier.label_choices ..
    have visible (r : Nat × CoverFrontier.Choice) (hr : r ∈ (named (nextName q.1.1) (stride ps) p).2.2) :
        r.2.1 ⊆ ports q.1.1 p.1.1 := by
      apply link
      rw [← same]
      exact List.mem_map_of_mem hr
    refine ⟨same.symm ▸ cert,visible,?_⟩
    intro r hr x hx
    have port := Finset.mem_sdiff.mp (port_outside_parts unique factorIn (visible r hr (List.mem_toFinset.mp hx)))
    exact Finset.mem_sdiff.mpr ⟨port.1,fun overlap => by
      rw [← keys] at overlap
      obtain ⟨block,hb,member⟩ := List.mem_flatten.mp (List.mem_toFinset.mp overlap)
      apply port.2
      rw [← CoverAdditive.parts_cover q.1.1 xs]
      exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨block,layout.subset hb,member⟩)⟩

def compile (q : WeightedQuery) (xs : Names) : Option Bundle := (raw q xs).map (annotate q)

theorem compiled_records {q : WeightedQuery} {xs : Names} {fs : Bundle} (h : compile q xs = some fs) :
    ∃ ps : List RawFactor, fs = annotate q ps ∧
      ps.map Prod.fst = CoverAdditive.parts q.1.1 xs ∧
      ∀ p ∈ ps, ProfitDemand.prepare q p.1 = some p.2 := by
  cases src : raw q xs with
  | none => simp [compile,src] at h
  | some ps =>
    have exactBundle : annotate q ps = fs := by simpa [compile,src] using h
    exact ⟨ps,exactBundle.symm,raw_regions src⟩

theorem compile_sound {q : WeightedQuery} {xs : Names} {fs : Bundle}
    (unique : xs.Nodup) (h : compile q xs = some fs) : BundleSound q xs fs := by
  obtain ⟨ps,rfl,layout,price⟩ := compiled_records h
  exact annotate_sound unique (by rw [layout]) (by rw [layout,CoverAdditive.parts_cover]) price

def emit (q : WeightedQuery) (xs : Names) (fs : Bundle) : WeightedQuery :=
  if baseline fs ≤ q.2+savingsMass fs then rewrite q xs fs else WeightedTwins.rejected

theorem emit_exact {q : WeightedQuery} {xs : Names} {fs : Bundle} (h : BundleSound q xs fs) :
    weightedWithin (emit q xs fs) ↔ weightedWithin q := by
  rw [rewrite_exact h]
  by_cases fits : baseline fs ≤ q.2 + savingsMass fs
  · simp [emit,fits]
  · simp [emit,fits,WeightedTwins.rejected_false]

def offer (q : WeightedQuery) (region : Names) : Option WeightedQuery :=
  let xs := region.dedup
  if CoverFrontier.contained xs (vertices q.1.1) then
    (compile q xs).bind (fun fs => if (allRows fs).length < xs.length then some (emit q xs fs) else none)
  else none

theorem offer_refines {q next : WeightedQuery} {region : Names} (h : offer q region = some next) :
    (weightedWithin q ↔ weightedWithin next) ∧
      (next = WeightedTwins.rejected ∨ (vertices next.1.1).length < (vertices q.1.1).length) := by
  unfold offer at h
  dsimp only at h
  split at h
  next active =>
    cases built : compile q region.dedup with
    | none => simp [built] at h
    | some fs =>
      simp only [built,Option.bind_some] at h
      split at h
      next shrinks =>
        have target := Option.some.inj h
        rw [← target]
        have distinct := List.nodup_dedup region
        have valid := compile_sound distinct built
        have contained := (CoverFrontier.contained_iff (xs := region.dedup) (ys := vertices q.1.1)).mp active
        have inside : region.dedup ⊆ vertices q.1.1 := fun _ hx =>
          List.mem_toFinset.mp (contained (List.mem_toFinset.mpr hx))
        refine ⟨(emit_exact valid).symm,?_⟩
        unfold emit
        split
        next => exact .inr (rewrite_smaller valid inside distinct shrinks)
        next => exact .inl rfl
      next => contradiction
  next => contradiction

theorem offer_exact {q next : WeightedQuery} {region : Names} (h : offer q region = some next) :
    weightedWithin q ↔ weightedWithin next := (offer_refines h).1

def pickRegion (q : WeightedQuery) (border : Names) : Names :=
  (vertices q.1.1).filter (fun x => !border.contains x)

def atBoundary (q : WeightedQuery) (border : Names) : Option WeightedQuery :=
  offer q (pickRegion q border)

def discover (width : Nat) (q : WeightedQuery) : Option WeightedQuery :=
  (CoverPlateau.regions width (vertices q.1.1)).findSome? (atBoundary q)

theorem discover_exact {q next : WeightedQuery} {width : Nat} (h : discover width q = some next) :
    weightedWithin q ↔ weightedWithin next := by
  obtain ⟨_,_,picked⟩ := List.exists_of_findSome?_eq_some h
  exact offer_exact picked

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite
