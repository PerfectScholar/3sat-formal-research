import ResidualSignedIncidence
import ResidualGuardStructure

/-! Recover the old block partition from signed incidence, without any original polarities. -/
namespace CanonicalResidual.SignedIncidence

open Cslib.Logic.PL ScopePadding DistinctSupports GuardDiscovery
open AutarkyProfile (parityImage parityMask)
open AutarkyProfile.UniqueBlocks

private theorem seen_lift {f : CNF Nat} {i v w : Nat} {b : Bool} (hi : i ∈ indices f)
    (h : seen (block f i) v w b = true) : seen (image f) (tag i v) (tag i w) b = true := by
  obtain ⟨r,hr,lit,⟨⟨u,c⟩,hc,same⟩⟩ := (seen_iff ..).mp h
  change u = w at same
  subst u
  exact (seen_iff ..).mpr ⟨r.relabel (tag i),copy_mem hi (List.mem_map_of_mem hr),
    tagged_mem_iff.mpr lit,(tag i w,c),tagged_mem_iff.mpr hc,rfl⟩

private theorem edge_lift {f : CNF Nat} {i v w : Nat} (hi : i ∈ indices f)
    (h : edge (block f i) v w = true) : edge (image f) (tag i v) (tag i w) = true := by
  simp only [edge,both,Bool.or_eq_true,Bool.and_eq_true] at h ⊢
  exact h.elim (fun ⟨a,b⟩ => Or.inl ⟨seen_lift hi a,seen_lift hi b⟩)
    (fun ⟨a,b⟩ => Or.inr ⟨seen_lift hi a,seen_lift hi b⟩)

private theorem edge_of_witnesses {g : CNF Nat} {v w : Nat}
    (proof : ∀ b : Bool, ∃ r ∈ g, (v,b) ∈ r ∧ w ∈ support r) :
    edge g v w = true := by
  have each (b : Bool) : seen g v w b = true := by
    obtain ⟨r,hr,hs,hw⟩ := proof b
    exact (seen_iff ..).mpr ⟨r,hr,hs,support_mem.mp hw⟩
  simp [edge,both,each]

theorem block_seen_hub {f : CNF Nat} {i v : Nat} (hi : i ∈ indices f)
    (large : 8 < v) (live : v ∈ (block f i).vars) :
    edge (image f) (tag i 0) (tag i v) = true := by
  apply edge_lift hi
  rw [block_as_parity,parityImage,edge_changed]
  apply edge_of_witnesses (autarkyPad_hub_both 8 (by decide) _ large _)
  simpa only [block_as_parity,parityImage,PolarityChange.vars_formula] using live

theorem block_bridge {f : CNF Nat} {i v : Nat} (hi : i ∈ indices f)
    (pos : 0 < v) (low : v ≤ 8) (live : v ∈ (block f i).vars) :
    ∃ w ∈ (block f i).vars, 8 < w ∧ edge (image f) (tag i v) (tag i w) = true := by
  let src := if i = 0 then f else []
  have used : v ∈ (autarkyPad 8 src).vars := by
    simpa only [block_as_parity,parityImage,PolarityChange.vars_formula] using live
  obtain ⟨w,hw,large,rows⟩ := autarkyPad_low_bridge 8 src pos low used
  refine ⟨w,?_,large,edge_lift hi ?_⟩
  · simpa only [block_as_parity,parityImage,PolarityChange.vars_formula] using hw
  · rw [block_as_parity,parityImage,edge_changed]
    exact edge_of_witnesses rows

theorem edge_stays {f : CNF Nat} {i j v w : Nat}
    (hv : InBlock f i v) (hw : InBlock f j w) (link : edge (image f) v w = true) :
    i = j := by
  have different {a b : Nat} (ha : InBlock f a v) (hb : InBlock f b w)
      (h : seen (image f) v w true = true) : a = b := by
    obtain ⟨r,hr,hit,⟨l,hl,lw⟩⟩ := (seen_iff ..).mp h
    rcases image_origin hr with ⟨k,_,inside⟩ | ⟨s,_,x,_,o,_,_,_,rfl⟩
    · have one : InBlock f k v := copy_origin inside (v,true) hit
      have two : InBlock f k w := lw ▸ copy_origin inside l hl
      exact (block_unique ha one).trans (block_unique hb two).symm
    · simp [boost] at hit
  simp only [edge,both,Bool.or_eq_true,Bool.and_eq_true] at link
  rcases link with a | b
  · exact different hv hw a.2
  · obtain ⟨r,hr,hit,⟨l,hl,lv⟩⟩ := (seen_iff ..).mp b.2
    rcases image_origin hr with ⟨k,_,inside⟩ | ⟨s,_,x,_,o,_,_,_,rfl⟩
    · have one : InBlock f k w := copy_origin inside (w,true) hit
      have two : InBlock f k v := lv ▸ copy_origin inside l hl
      exact (block_unique hv two).trans (block_unique hw one).symm
    · simp [boost] at hit

attribute [local irreducible] image

private theorem in_copy_image {f : CNF Nat} {i w : Nat} (hi : i ∈ indices f)
    (belongs : InBlock f i w) : w ∈ (image f).distinctVars := by
  obtain ⟨v,hv,rfl⟩ := belongs
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp hv
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r.relabel (tag i),
    copy_mem hi (List.mem_map_of_mem hr),b,tagged_mem_iff.mpr lit⟩)

private theorem expand_mono (f : CNF Nat) {a b : List Nat} (sub : a ⊆ b) :
    expand f a ⊆ expand f b := by
  intro v hv
  obtain ⟨live,found⟩ := (expand_iff ..).mp hv
  exact (expand_iff ..).mpr ⟨live,found.elim (fun h => Or.inl (sub h))
    (fun ⟨u,hu,e⟩ => Or.inr ⟨u,sub hu,e⟩)⟩

private theorem to_hub_two {f : CNF Nat} {i v : Nat} (hi : i ∈ indices f) (hv : InBlock f i v) :
    tag i 0 ∈ expand (image f) (expand (image f) [v]) := by
  have hub := in_copy_image hi (anchor_in f i (v := 0) (by decide))
  obtain ⟨u,hu,rfl⟩ := hv
  by_cases zero : u = 0
  · subst u
    exact (expand_iff ..).mpr ⟨hub,Or.inl ((expand_iff ..).mpr ⟨hub,Or.inl (by simp)⟩)⟩
  · by_cases large : 8 < u
    · have h := block_seen_hub hi large hu
      rw [edge_comm] at h
      exact (expand_iff ..).mpr ⟨hub,Or.inl ((expand_iff ..).mpr
        ⟨hub,Or.inr ⟨tag i u,by simp,h⟩⟩)⟩
    · obtain ⟨w,hw,high,signed⟩ := block_bridge hi (Nat.pos_of_ne_zero zero) (by omega) hu
      have live := in_copy_image hi (show InBlock f i (tag i w) from ⟨w,hw,rfl⟩)
      have h := block_seen_hub hi high hw
      rw [edge_comm] at h
      exact (expand_iff ..).mpr ⟨hub,Or.inr
        ⟨tag i w,(expand_iff ..).mpr ⟨live,Or.inr ⟨tag i u,by simp,signed⟩⟩,h⟩⟩

private theorem from_hub_two {f : CNF Nat} {i v : Nat} (hi : i ∈ indices f) (hv : InBlock f i v) :
    v ∈ expand (image f) (expand (image f) [tag i 0]) := by
  have live := in_copy_image hi hv
  obtain ⟨u,hu,rfl⟩ := hv
  by_cases zero : u = 0
  · subst u
    exact (expand_iff ..).mpr ⟨live,Or.inl ((expand_iff ..).mpr ⟨live,Or.inl (by simp)⟩)⟩
  · by_cases large : 8 < u
    · exact (expand_iff ..).mpr ⟨live,Or.inl ((expand_iff ..).mpr
        ⟨live,Or.inr ⟨tag i 0,by simp,block_seen_hub hi large hu⟩⟩)⟩
    · obtain ⟨w,hw,high,signed⟩ := block_bridge hi (Nat.pos_of_ne_zero zero) (by omega) hu
      have other := in_copy_image hi (show InBlock f i (tag i w) from ⟨w,hw,rfl⟩)
      rw [edge_comm] at signed
      exact (expand_iff ..).mpr ⟨live,Or.inr
        ⟨tag i w,(expand_iff ..).mpr ⟨other,Or.inr ⟨tag i 0,by simp,block_seen_hub hi high hw⟩⟩,signed⟩⟩

private theorem expand_stays {f : CNF Nat} {i : Nat} {names : List Nat}
    (old : ∀ v ∈ names, InBlock f i v) : ∀ v ∈ expand (image f) names, InBlock f i v := by
  intro v hv
  obtain ⟨live,current | ⟨w,hw,link⟩⟩ := (expand_iff ..).mp hv
  · exact old v current
  · obtain ⟨j,_,u,hu,tagged⟩ := image_name (f := f) (CNF.mem_distinctVars.mp live)
    have belongs : InBlock f j v := ⟨u,hu,tagged⟩
    exact (edge_stays (old w hw) belongs link).symm ▸ belongs

theorem image_region {f : CNF Nat} {i v w : Nat} (hi : i ∈ indices f)
    (hv : InBlock f i v) : w ∈ region (image f) v ↔ InBlock f i w := by
  change w ∈ expand (image f) (expand (image f) (expand (image f) (expand (image f) [v]))) ↔ _
  refine ⟨expand_stays (expand_stays (expand_stays (expand_stays (fun u hu => ?_)))) w,?_⟩
  · have equal : u = v := List.mem_singleton.mp hu
    rwa [equal]
  · intro hw
    have sub : [tag i 0] ⊆ expand (image f) (expand (image f) [v]) := by
      intro u hu
      rw [List.mem_singleton.mp hu]
      exact to_hub_two hi hv
    exact expand_mono _ (expand_mono _ sub) (from_hub_two hi hw)

theorem copy_noncrossing {f : CNF Nat} {i : Nat} (hi : i ∈ indices f) {r : Clause Nat}
    (used : r ∈ copy f i) : crossing (image f) r = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨l,hl,bad⟩ := List.any_eq_true.mp h
  have inside := (inside_iff ..).mpr fun q hq => (image_region hi (copy_origin used l hl)).mpr (copy_origin used q hq)
  simp [inside] at bad

theorem boost_crossing {f : CNF Nat} {i j v : Nat} (hi : i ∈ indices f)
    (live : v ∈ (block f i).vars) (diff : j ≠ i) : crossing (image f) (boost i v j) = true := by
  apply List.any_eq_true.mpr
  refine ⟨(tag i v,false),by simp [boost],?_⟩
  simp only [Bool.not_eq_true',← Bool.not_eq_true]
  intro h
  have in_ := (inside_iff ..).mp h (tag j 2,false) (by simp [boost])
  have own : InBlock f i (tag i v) := ⟨v,live,rfl⟩
  have eq := block_unique ((image_region hi own).mp in_) (anchor_in f j (by decide))
  exact diff eq.symm

theorem cross_negative {f : CNF Nat} {r : Clause Nat} (used : r ∈ crossRows (image f)) :
    ∀ l ∈ r, l.2 = false := by
  obtain ⟨hr,cross⟩ := List.mem_filter.mp used
  rcases image_origin hr with ⟨i,hi,inside⟩ | ⟨_,_,_,_,_,_,_,_,rfl⟩
  · rw [copy_noncrossing hi inside] at cross
    contradiction
  · intro l hl
    simp only [boost,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> rfl

end CanonicalResidual.SignedIncidence

#print axioms CanonicalResidual.SignedIncidence.image_region
#print axioms CanonicalResidual.SignedIncidence.cross_negative
