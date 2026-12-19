import ResidualJointBoundaryUnateFourValidate
import ResidualPairProjectionSupportNative

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour

open Cslib.Logic.PL
open PairProjectionSupport (lists mem_lists)

set_option maxHeartbeats 1000000
set_option maxRecDepth 13000

def containsAll (need row : Word) : Bool := need.all row.contains

theorem contains_all {need row : Word} :
    containsAll need row = true ↔ need.toFinset ⊆ row.toFinset := by
  rw [containsAll,List.all_eq_true]
  simp only [List.contains_iff_mem]
  exact ⟨fun h _ seen => List.mem_toFinset.mpr (h _ (List.mem_toFinset.mp seen)),
    fun h _ seen => List.mem_toFinset.mp (h (List.mem_toFinset.mpr seen))⟩

def harvest (f : Table) (pin : Word) : Table :=
  ((f.filter (containsAll pin)).map (outLeft pin)).dedup

theorem mem_harvest {f : Table} {pin part : Word} :
    part ∈ harvest f pin ↔ ∃ row ∈ f,pin.toFinset ⊆ row.toFinset ∧ outLeft pin row = part := by
  simp only [harvest,List.mem_dedup,List.mem_map,List.mem_filter,contains_all]
  constructor
  · rintro ⟨row,⟨hr,sub⟩,eq⟩
    exact ⟨row,hr,sub,eq⟩
  · rintro ⟨row,hr,sub,eq⟩
    exact ⟨row,⟨hr,sub⟩,eq⟩

theorem harvest_canonical {v : Word} {f : Table} (wf : CanonicalTable v f) (pin : Word) :
    CanonicalTable v (harvest f pin) := by
  refine ⟨List.nodup_dedup _,?_⟩
  intro r used
  obtain ⟨c,hc,_,rfl⟩ := mem_harvest.mp used
  exact canonical_filter (wf.2 c hc) _

private theorem out_set (pin row : Word) :
    (outLeft pin row).toFinset = row.toFinset \ pin.toFinset := by
  ext x
  simp [outLeft]

private theorem subtract_cross {s t : Row} (apart : Disjoint s t) :
    (s ∪ t) \ s = t := by
  ext x
  constructor
  · intro hx
    obtain ⟨seen,off⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp seen).resolve_left off
  · intro hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx,
      fun both => Finset.disjoint_left.mp apart both hx⟩

theorem harvest_side {f : Table} {l r : Board} (fact : Factor (sets f) l r) {pin : Word}
    (anchor : pin.toFinset ∈ l) : sets (harvest f pin) = r := by
  ext t
  constructor
  · intro found
    obtain ⟨part,hpart,eq⟩ := mem_sets.mp found
    obtain ⟨row,used,sub,portion⟩ := mem_harvest.mp hpart
    have openRow : row.toFinset ∈ product l r :=
      fact.2.2.2 ▸ mem_sets.mpr ⟨row,used,rfl⟩
    obtain ⟨a,ha,b,hb,ret⟩ := mem_product.mp openRow
    have inA : pin.toFinset ⊆ a := by
      intro v seen
      have both : v ∈ a ∪ b := ret.symm ▸ sub seen
      exact (Finset.mem_union.mp both).resolve_right
        (Finset.disjoint_left.mp (fact.2.2.1 _ anchor b hb) seen)
    have same : pin.toFinset = a :=
      Finset.eq_of_subset_of_card_le inA (by rw [fact.1 a ha,fact.1 _ anchor])
    have isPart : t = b := by
      rw [← eq,← portion,out_set,← ret,same,subtract_cross (fact.2.2.1 a ha b hb)]
    exact isPart.symm ▸ hb
  · intro ht
    have appears : pin.toFinset ∪ t ∈ sets f :=
      fact.2.2.2.symm ▸ mem_product.mpr ⟨_,anchor,t,ht,rfl⟩
    obtain ⟨row,used,same⟩ := mem_sets.mp appears
    have inclusive : pin.toFinset ⊆ row.toFinset := by rw [same]; exact Finset.subset_union_left
    exact mem_sets.mpr ⟨outLeft pin row,mem_harvest.mpr ⟨row,used,inclusive,rfl⟩,
      by rw [out_set,same,subtract_cross (fact.2.2.1 _ anchor t ht)]⟩

private theorem flip_factor {f l r : Board} (fact : Factor f l r) : Factor f r l := by
  refine ⟨fact.2.1,fact.1,fun t ht s hs => (fact.2.2.1 s hs t ht).symm,?_⟩
  rw [fact.2.2.2]
  ext c
  simp only [mem_product]
  exact ⟨fun ⟨s,hs,t,ht,eq⟩ => ⟨t,ht,s,hs,(Finset.union_comm ..).trans eq⟩,
    fun ⟨t,ht,s,hs,eq⟩ => ⟨s,hs,t,ht,(Finset.union_comm ..).trans eq⟩⟩

def rebuild (f : Table) (pin : Word) : Split :=
  (harvest f (outLeft pin (f.headD [])),harvest f pin)

def trial (f : Table) (pin : Word) : Option Split :=
  let p := rebuild f pin
  if validate f p then some p else none

def discover (f : Table) : Option Split :=
  (lists 2 (f.headD [])).findSome? (trial f)

private theorem rebuild_canonical {v : Word} {f : Table} (wf : CanonicalTable v f) (pin : Word) :
    CanonicalTable v (rebuild f pin).1 ∧ CanonicalTable v (rebuild f pin).2 :=
  ⟨harvest_canonical wf _,harvest_canonical wf _⟩

theorem discover_exact {v : Word} (nv : v.Nodup) {f : Table} (wf : CanonicalTable v f)
    {p : Split} (hit : discover f = some p) :
    CanonicalTable v p.1 ∧ CanonicalTable v p.2 ∧ Factor (sets f) (sets p.1) (sets p.2) := by
  obtain ⟨_,pin,_,_,accepted,_⟩ := List.findSome?_eq_some_iff.mp hit
  change (if validate f (rebuild f pin) then some (rebuild f pin) else none) = some p at accepted
  split at accepted
  · rename_i yes
    cases Option.some.inj accepted
    obtain ⟨left,right⟩ := rebuild_canonical wf pin
    exact ⟨left,right,(validate_exact nv wf left right).mp yes⟩
  · contradiction

theorem discover_complete {v : Word} (nv : v.Nodup) {f : Table} (wf : CanonicalTable v f)
    (live : f ≠ []) (fact : HasFactor (sets f)) : (discover f).isSome = true := by
  obtain ⟨l,r,known⟩ := fact
  have used : f.headD [] ∈ f := by cases f <;> simp_all
  have anchor : (f.headD []).toFinset ∈ product l r :=
    known.2.2.2 ▸ mem_sets.mpr ⟨_,used,rfl⟩
  obtain ⟨s,hs,t,ht,split⟩ := mem_product.mp anchor
  let pin := s.sort
  have eqPin : pin.toFinset = s := by ext x; simp [pin]
  have small : pin.length ≤ 2 := by simp [pin,known.1 s hs]
  have subset : pin ⊆ f.headD [] := by
    intro x hx
    have atS : x ∈ s := by simpa [pin] using hx
    exact List.mem_toFinset.mp (split ▸ Finset.mem_union_left t atS)
  have offered : pin ∈ lists 2 (f.headD []) := (mem_lists ..).mpr ⟨small,subset⟩
  have other : (outLeft pin (f.headD [])).toFinset = t := by
    rw [out_set,eqPin,← split,subtract_cross (known.2.2.1 s hs t ht)]
  obtain ⟨cf,df⟩ := rebuild_canonical wf pin
  have left : sets (rebuild f pin).1 = l :=
    harvest_side (flip_factor known) (other.symm ▸ ht)
  have right : sets (rebuild f pin).2 = r :=
    harvest_side known (eqPin.symm ▸ hs)
  have verified : validate f (rebuild f pin) = true := (validate_exact nv wf cf df).mpr
    (by rw [left,right]; exact known)
  have has : trial f pin = some (rebuild f pin) := by simp [trial,verified]
  cases verdict : discover f
  · have absent := List.findSome?_eq_none_iff.mp verdict pin offered
    rw [has] at absent
    contradiction
  · rfl

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour
