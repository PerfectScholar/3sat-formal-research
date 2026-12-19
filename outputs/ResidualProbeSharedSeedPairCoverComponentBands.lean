import ResidualProbeSharedSeedPairCoverComplementSeparatorClosureNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open CoverPlateau (score listScore minFold)
open ComplementJoin (totalCost reserve reduced)
open ComplementSeparator.Repeated (Supports complete_supports local_cover_iff iterate_bounds)

abbrev Input := Edges × Edges
abbrev Band := Nat × Nat

structure Certified (p : Input) (band : Band) : Prop where
  upper : weightedWithin (p,band.2)
  lower : ∀ b, weightedWithin (p,b) → band.1 ≤ b

theorem full_cover (p : Input) : weightedWithin (p,totalCost (p,0)) := by
  have unique : (vertices p.1).Nodup := List.nodup_dedup _
  refine ⟨(vertices p.1).toFinset,?_,?_⟩
  · exact fun e he => .inl (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩))
  · exact (CoverPlateau.listScore_eq _ unique).ge

theorem exact_certified {p : Input} {price : Nat} (exactPrice : RookComponentPrice.Exact p price) :
    Certified p (price,price) :=
  ⟨(exactPrice.within price).mp le_rfl,fun _ yes => (exactPrice.within _).mpr yes⟩

theorem band_exact {p : Input} {band : Band} (cert : Certified p band) (closed : band.1 = band.2) :
    RookComponentPrice.Exact p band.1 := by
  obtain ⟨s,hit,price⟩ := cert.upper
  let t := s ∩ (vertices p.1).toFinset
  have covers : edgeCover p.1 t := by
    intro e he
    exact (hit e he).imp
      (fun hx => Finset.mem_inter.mpr ⟨hx,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)⟩)
      (fun hx => Finset.mem_inter.mpr ⟨hx,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩)⟩)
  have upper : score p.2 t ≤ band.2 :=
    (Finset.sum_le_sum_of_subset Finset.inter_subset_left).trans price
  have lower : band.1 ≤ score p.2 t := cert.lower _ ⟨t,covers,le_rfl⟩
  exact ⟨⟨t,Finset.inter_subset_right,covers,lower.antisymm' (upper.trans_eq closed.symm)⟩,
    fun s hs => cert.lower _ ⟨s,hs,le_rfl⟩⟩

def partBand (p : Input) (total : Nat) (part : List Nat) : Band :=
  let outside := total - listScore p.2 part
  match RookComponentPrice.minimum (CoverPlateau.inner p.1 part,p.2) with
  | some price => (outside + price,outside + price)
  | none => (outside,total)

theorem part_upper {p : Input} {part : List Nat} (valid : part.Nodup ∧ part ⊆ vertices p.1) :
    weightedWithin (p,(partBand p (totalCost (p,0)) part).2) := by
  cases priced : RookComponentPrice.minimum (CoverPlateau.inner p.1 part,p.2) with
  | none => simpa [partBand,priced] using full_cover p
  | some price =>
    let outside := totalCost (p,0) - listScore p.2 part
    let q : WeightedQuery := (p,outside+price)
    have cost : reserve q (totalCost q) part = outside := rfl
    have localOK : weightedWithin (reduced q (totalCost q) part) := by
      have hit := ((RookComponentPrice.minimum_exact priced).within price).mp le_rfl
      change weightedWithin ((CoverPlateau.inner p.1 part,p.2),outside+price-reserve q (totalCost q) part)
      rwa [cost,Nat.add_comm outside price,Nat.add_sub_cancel]
    have result : weightedWithin q := ComplementJoin.restore_cover_of_part valid.2 valid.1 (by
      rw [cost]
      exact Nat.le_add_right ..) localOK
    simpa [partBand,priced,q,outside] using result

theorem part_lower {p : Input} {part : List Nat} {b : Nat}
    (valid : part.Nodup ∧ part ⊆ vertices p.1)
    (supported : Supports (p,b) part) : (partBand p (totalCost (p,0)) part).1 ≤ b := by
  have ⟨pay,localOK⟩ := (local_cover_iff valid).mpr supported
  let outside := totalCost (p,0) - listScore p.2 part
  change outside ≤ b at pay
  cases priced : RookComponentPrice.minimum (CoverPlateau.inner p.1 part,p.2) with
  | none => simpa [partBand,priced,outside] using pay
  | some price =>
    have localLower := ((RookComponentPrice.minimum_exact priced).within (b-outside)).mpr localOK
    simp only [partBand,priced]
    change outside + price ≤ b
    omega

def merge (bs : List Band) (full : Nat) : Band :=
  (minFold (bs.map Prod.fst) full,minFold (bs.map Prod.snd) full)

theorem merge_upper {p : Input} {bs : List Band}
    (upper : ∀ b ∈ bs, weightedWithin (p,b.2)) :
    weightedWithin (p,(merge bs (totalCost (p,0))).2) := by
  obtain ⟨which,_⟩ := CoverPlateau.minFold_spec (bs.map Prod.snd) (totalCost (p,0))
  change weightedWithin (p,minFold (bs.map Prod.snd) (totalCost (p,0)))
  rcases List.mem_cons.mp which with all | smaller
  · rw [all]
    exact full_cover p
  · obtain ⟨b,present,eq⟩ := List.mem_map.mp smaller
    rw [← eq]
    exact upper b present

theorem merge_lower {bs : List Band} {full : Nat} {b : Band} (seen : b ∈ bs) :
    (merge bs full).1 ≤ b.1 :=
  (CoverPlateau.minFold_spec (bs.map Prod.fst) full).2 _
    (List.mem_cons_of_mem _ (List.mem_map_of_mem seen))

def separatorBands (cap : Nat) (p : Input) : Band :=
  let full := totalCost (p,0)
  let leaves := (ComplementSeparator.Repeated.run cap (ComplementSeparator.input p.1)).2
  merge (leaves.map (partBand p full)) full

theorem separator_certified (cap : Nat) (p : Input) : Certified p (separatorBands cap p) := by
  let base := ComplementSeparator.input p.1
  let leaves := (ComplementSeparator.Repeated.run cap base).2
  have valid (part : List Nat) (seen : part ∈ leaves) : part.Nodup ∧ part ⊆ vertices p.1 :=
    (ComplementSeparator.Repeated.iterate_bounds cap base (ComplementSeparator.Repeated.fuel cap base)).1
      part (List.mem_append_right _ seen)
  constructor
  · apply merge_upper
    intro b present
    obtain ⟨part,seen,rfl⟩ := List.mem_map.mp present
    exact part_upper (valid part seen)
  · intro b feasible
    obtain ⟨part,seen,inside⟩ := (complete_supports cap (p,b)).mpr feasible
    exact (merge_lower (List.mem_map_of_mem seen)).trans (part_lower (valid part seen) inside)

def estimate (cap : Nat) (p : Input) : Band :=
  match RookComponentPrice.localMinimum p with
  | some exactPrice => (exactPrice,exactPrice)
  | none => separatorBands cap p

theorem estimate_certified (cap : Nat) (p : Input) : Certified p (estimate cap p) := by
  cases found : RookComponentPrice.localMinimum p with
  | none => simpa [estimate,found] using separator_certified cap p
  | some value => simpa [estimate,found] using exact_certified (RookComponentPrice.local_optimum found)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands
