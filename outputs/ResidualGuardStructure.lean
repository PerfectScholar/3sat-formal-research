import ResidualGuardDiscovery
import ResidualUniqueAutarkyShape

/-! In the previous obstruction, the positive clauses expose the hidden block partition. -/
namespace CanonicalResidual.GuardDiscovery

open Cslib.Logic.PL ScopePadding DistinctSupports SupportBlindReduction
open AutarkyProfile (parityMask parityImage)
open AutarkyProfile.UniqueBlocks

def InBlock (f : CNF Nat) (i w : Nat) : Prop :=
  ∃ v ∈ (block f i).vars, w = tag i v

theorem block_unique {f : CNF Nat} {i j w : Nat}
    (a : InBlock f i w) (b : InBlock f j w) : i = j := by
  obtain ⟨u,_,rfl⟩ := a
  obtain ⟨v,_,eq⟩ := b
  exact (Nat.pair_eq_pair.mp eq).1

theorem anchor_in (f : CNF Nat) (i : Nat) {v : Nat} (small : v < fenceSize (autarkyCap 8)) :
    InBlock f i (tag i v) := ⟨v,block_anchor f i small,rfl⟩

theorem copy_origin {f : CNF Nat} {i : Nat} {r : Clause Nat}
    (hr : r ∈ copy f i) : ∀ l ∈ r, InBlock f i l.1 := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  intro l hl
  obtain ⟨⟨v,b⟩,mem,rfl⟩ := List.mem_map.mp hl
  exact ⟨v,CNF.mem_vars.mpr ⟨c,hc,b,mem⟩,rfl⟩

theorem image_origin {f : CNF Nat} {r : Clause Nat} (hr : r ∈ image f) :
    (∃ i ∈ indices f, r ∈ copy f i) ∨
      ∃ i ∈ indices f, ∃ v ∈ (block f i).vars, ∃ j ∈ indices f,
        j ≠ 0 ∧ j ≠ i ∧ r = boost i v j := by
  rcases List.mem_append.mp (List.mem_dedup.mp hr) with local_ | cross
  · exact Or.inl (List.mem_flatMap.mp local_)
  · obtain ⟨i,hi,v,hv,_,_,j,hj,pos,diff,eq⟩ := boost_origin cross
    exact Or.inr ⟨i,hi,v,hv,j,hj,pos,diff,eq⟩

attribute [local irreducible] image

private theorem positive_copy {f : CNF Nat} {r : Clause Nat}
    (used : r ∈ image f) (pos : positive r = true) :
    ∃ i ∈ indices f, r ∈ copy f i := by
  rcases image_origin used with h | ⟨i,_,v,_,j,_,_,_,rfl⟩
  · exact h
  · simp [positive,boost] at pos

theorem tagged_mem_iff {i v : Nat} {b : Bool} {r : Clause Nat} :
    (tag i v,b) ∈ r.relabel (tag i) ↔ (v,b) ∈ r := by
  constructor
  · intro h
    obtain ⟨⟨w,c⟩,hw,eq⟩ := List.mem_map.mp h
    obtain ⟨hwv,hcb⟩ : tag i w = tag i v ∧ c = b := Prod.mk.injEq .. |>.mp eq
    rw [← tag_injective i hwv,← hcb]
    exact hw
  · exact List.mem_map_of_mem

private theorem tagged_support {i v : Nat} {r : Clause Nat} :
    tag i v ∈ support (r.relabel (tag i)) ↔ v ∈ support r := by
  rw [support_relabel]
  constructor
  · intro h
    obtain ⟨w,hw,e⟩ := Finset.mem_image.mp h
    rwa [tag_injective i e] at hw
  · exact Finset.mem_image_of_mem _

theorem hub_clause (f : CNF Nat) (i : Nat) {v : Nat} (used : v ∈ (block f i).vars) :
    ∃ r ∈ copy f i, positive r = true ∧
      tag i 0 ∈ support r ∧ tag i v ∈ support r := by
  let src := if i = 0 then f else []
  have seen : v ∈ (autarkyPad 8 src).vars := by
    simpa only [block_as_parity,parityImage,PolarityChange.vars_formula] using used
  obtain ⟨r,hr,h0,hv,pos⟩ := autarkyPad_hub_with 8 src seen (slot := 1) (by decide) (by decide)
  let s := PolarityChange.row parityMask r
  have typed : s ∈ block f i := by
    rw [block_as_parity]
    exact List.mem_map_of_mem hr
  have sign : (1,true) ∈ s := List.mem_map_of_mem (f := PolarityChange.lit parityMask) pos
  refine ⟨s.relabel (tag i),List.mem_map_of_mem typed,?_,tagged_support.mpr ?_,tagged_support.mpr ?_⟩
  · exact List.any_eq_true.mpr ⟨(tag i 1,true),tagged_mem_iff.mpr sign,rfl⟩
  · simpa only [s,PolarityChange.support_row] using h0
  · simpa only [s,PolarityChange.support_row] using hv

theorem adjacent_hub {f : CNF Nat} {i : Nat} (hi : i ∈ indices f) {v : Nat}
    (inside_ : InBlock f i v) :
    adjacent (image f) (tag i 0) v = true ∧ adjacent (image f) v (tag i 0) = true := by
  obtain ⟨w,hw,rfl⟩ := inside_
  obtain ⟨r,hr,pos,hub,atName⟩ := hub_clause f i hw
  have a := support_mem.mp hub
  have b := support_mem.mp atName
  exact ⟨(adjacent_iff ..).mpr ⟨r,copy_mem hi hr,pos,a,b⟩,
    (adjacent_iff ..).mpr ⟨r,copy_mem hi hr,pos,b,a⟩⟩

theorem region_subset {f : CNF Nat} {i v h : Nat} (seed : InBlock f i h)
    (member : v ∈ neighborhood (image f) h) : InBlock f i v := by
  obtain ⟨r,hr,pos,⟨l,hl,lh⟩,⟨q,hq,qv⟩⟩ :=
    (adjacent_iff ..).mp (neighborhood_iff.mp member)
  obtain ⟨j,_,copyRow⟩ := positive_copy hr pos
  have atSeed : InBlock f j h := lh ▸ copy_origin copyRow l hl
  have same := block_unique seed atSeed
  exact same.symm ▸ (qv ▸ copy_origin copyRow q hq)

theorem region_full {f : CNF Nat} {i h : Nat} (hi : i ∈ indices f) (seed : InBlock f i h)
    (cl : closed (image f) (neighborhood (image f) h) = true) :
    ∀ v, v ∈ neighborhood (image f) h ↔ InBlock f i v := by
  intro v
  refine ⟨region_subset seed,?_⟩
  intro atV
  have hub : tag i 0 ∈ neighborhood (image f) h := neighborhood_iff.mpr (adjacent_hub hi seed).2
  obtain ⟨r,hr,sign,⟨l,hl,e⟩,⟨q,hq,rfl⟩⟩ :=
    (adjacent_iff ..).mp (adjacent_hub hi atV).1
  have touch : ∃ p ∈ r, p.1 ∈ neighborhood (image f) h := ⟨l,hl,e.symm ▸ hub⟩
  exact (closed_iff ..).mp cl r hr sign touch q hq

theorem hub_region {f : CNF Nat} {i : Nat} (hi : i ∈ indices f) :
    ∀ v, v ∈ neighborhood (image f) (tag i 0) ↔ InBlock f i v :=
  fun v => ⟨region_subset (anchor_in f i (by decide)),
    fun h => neighborhood_iff.mpr (adjacent_hub hi h).1⟩

theorem anchored_closed {f : CNF Nat} {i : Nat} (hi : i ∈ indices f) :
    closed (image f) (neighborhood (image f) (tag i 0)) = true := by
  apply (closed_iff ..).mpr
  intro r hr pos h l hl
  obtain ⟨q,hq,inB⟩ := h
  obtain ⟨j,_,inside_⟩ := positive_copy hr pos
  have same := block_unique ((hub_region hi q.1).mp inB) (copy_origin inside_ q hq)
  exact (hub_region hi l.1).mpr (same.symm ▸ copy_origin inside_ l hl)

theorem plan_block {f : CNF Nat} {p : Plan} (used : p ∈ plans (image f)) :
    ∃ i ∈ indices f, ∀ w, w ∈ p.1 ↔ InBlock f i w := by
  obtain ⟨h,hh,b,eq,_⟩ := plan_mem.mp used
  obtain ⟨i,hi,v,hv,same⟩ := image_name (f := f) (CNF.mem_distinctVars.mp hh)
  have names : p.1 = neighborhood (image f) h := congrArg Prod.fst eq
  have cl := plan_closed used
  rw [names] at cl
  refine ⟨i,hi,fun w => ?_⟩
  rw [names]
  exact region_full (f := f) hi ⟨v,hv,same⟩ cl w

theorem local_exact {f : CNF Nat} {i : Nat} (shape : DistinctThree f) (hi : i ∈ indices f)
    {names : List Nat} (region : ∀ v, v ∈ names ↔ InBlock f i v) {r : Clause Nat} :
    r ∈ localRows (image f) names ↔ r ∈ copy f i := by
  constructor
  · intro hr
    obtain ⟨used,tested⟩ := List.mem_filter.mp hr
    have all := (inside_iff ..).mp tested
    rcases image_origin used with ⟨j,_,loc⟩ | ⟨j,_,v,hv,k,_,_,diff,rfl⟩
    · have notEmpty : r ≠ [] := by
        have len := ((image_shape shape).1 r used).1
        intro h
        simp [h] at len
      obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ notEmpty
      have same := block_unique ((region _).mp (all l hl)) (copy_origin loc l hl)
      exact same.symm ▸ loc
    · have target : InBlock f i (tag j v) := (region _).mp (all (tag j v,false) (by simp [boost]))
      have anchor : InBlock f i (tag k 2) := (region _).mp (all (tag k 2,false) (by simp [boost]))
      have ij := block_unique target ⟨v,hv,rfl⟩
      have ik := block_unique anchor (anchor_in f k (by decide))
      exact (diff (ik.symm.trans ij)).elim
  · intro hr
    apply List.mem_filter.mpr
    exact ⟨copy_mem hi hr,(inside_iff ..).mpr fun l hl => (region _).mpr (copy_origin hr l hl)⟩

theorem hub_sign {f : CNF Nat} {i v : Nat} {b : Bool} {r : Clause Nat}
    (hr : r ∈ copy f i) (hub : tag i 0 ∈ support r)
    (hit : (tag i v,b) ∈ r) (nonzero : v ≠ 0) : b = guardModel v := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have originalHub := tagged_support.mp hub
  have literal := tagged_mem_iff.mp hit
  rw [block_as_parity] at hs
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  rw [PolarityChange.support_row] at originalHub
  obtain ⟨⟨w,tb⟩,mem,eq⟩ := List.mem_map.mp literal
  have same : w = v := congrArg Prod.fst eq
  subst w
  have bit := autarkyPad_hub_sign ht originalHub mem nonzero
  change tb = true at bit
  subst tb
  exact (congrArg Prod.snd eq).symm

end CanonicalResidual.GuardDiscovery

#print axioms CanonicalResidual.GuardDiscovery.hub_region
#print axioms CanonicalResidual.GuardDiscovery.plan_block
