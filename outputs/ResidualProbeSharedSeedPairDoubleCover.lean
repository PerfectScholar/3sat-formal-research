import ResidualProbeSharedSeedPairMatchingCover

/-! Recover persistent vertices from the optimum of a bipartite double cover. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover

open Cslib.Logic.PL Cslib.Complexity
open Pivot (Exact drop drop_iff)

def leftCopy (v : Nat) : Nat := 2*v
def rightCopy (v : Nat) : Nat := 2*v+1

def lifted (es : Edges) : Edges :=
  es.flatMap fun e => [(leftCopy e.1,rightCopy e.2),(leftCopy e.2,rightCopy e.1)]

private theorem left_injective : Function.Injective leftCopy := by
  intro a b h; unfold leftCopy at h; omega

private theorem right_injective : Function.Injective rightCopy := by
  intro a b h; unfold rightCopy at h; omega

private theorem different (a b : Nat) : leftCopy a ≠ rightCopy b := by
  unfold leftCopy rightCopy
  omega

theorem lifted_bipartite (es : Edges) : Bipartite (lifted es) := by
  refine ⟨fun z => z % 2 == 0,?_⟩
  intro f found
  obtain ⟨e,_,listed⟩ := List.mem_flatMap.mp found
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
  have even (v : Nat) : leftCopy v % 2 = 0 := by unfold leftCopy; omega
  have odd (v : Nat) : rightCopy v % 2 = 1 := by unfold rightCopy; omega
  rcases listed with rfl | rfl <;> simp [even,odd]

def packed (a b : Finset Nat) : Finset Nat := (a.image leftCopy) ∪ (b.image rightCopy)

@[simp] theorem left_mem {a b : Finset Nat} {v : Nat} : leftCopy v ∈ packed a b ↔ v ∈ a := by
  simp only [packed,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (⟨u,hu,eq⟩ | ⟨u,_,eq⟩)
    · exact (left_injective eq) ▸ hu
    · exact ((different v u) eq.symm).elim
  · exact fun h => Or.inl ⟨v,h,rfl⟩

@[simp] theorem right_mem {a b : Finset Nat} {v : Nat} : rightCopy v ∈ packed a b ↔ v ∈ b := by
  simp only [packed,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (⟨u,_,eq⟩ | ⟨u,hu,eq⟩)
    · exact ((different u v) eq).elim
    · exact (right_injective eq) ▸ hu
  · exact fun h => Or.inr ⟨v,h,rfl⟩

theorem packed_card (a b : Finset Nat) : (packed a b).card = a.card+b.card := by
  have sep : Disjoint (a.image leftCopy) (b.image rightCopy) := by
    refine Finset.disjoint_left.mpr fun z hl hr => ?_
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hl
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hr
    exact different _ _ (hu.trans hv.symm)
  rw [packed,Finset.card_union_of_disjoint sep,Finset.card_image_of_injective _ left_injective,
    Finset.card_image_of_injective _ right_injective]

theorem packed_cover {es : Edges} {a b : Finset Nat} :
    edgeCover (lifted es) (packed a b) ↔
      ∀ e ∈ es,(e.1 ∈ a ∨ e.2 ∈ b) ∧ (e.2 ∈ a ∨ e.1 ∈ b) := by
  constructor
  · intro cover e he
    have forward : (leftCopy e.1,rightCopy e.2) ∈ lifted es := List.mem_flatMap.mpr ⟨e,he,by simp⟩
    have reverse : (leftCopy e.2,rightCopy e.1) ∈ lifted es := List.mem_flatMap.mpr ⟨e,he,by simp⟩
    exact ⟨by simpa using cover _ forward,by simpa using cover _ reverse⟩
  · intro hit f hf
    obtain ⟨e,he,available⟩ := List.mem_flatMap.mp hf
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at available
    rcases available with rfl | rfl
    · simpa using (hit e he).1
    · simpa using (hit e he).2

def leftSet (es : Edges) (s : Finset Nat) : Finset Nat :=
  (vertices es).toFinset.filter fun v => leftCopy v ∈ s

def rightSet (es : Edges) (s : Finset Nat) : Finset Nat :=
  (vertices es).toFinset.filter fun v => rightCopy v ∈ s

def both (es : Edges) (s : Finset Nat) : Finset Nat := leftSet es s ∩ rightSet es s
def either (es : Edges) (s : Finset Nat) : Finset Nat := leftSet es s ∪ rightSet es s

theorem lifted_name {es : Edges} {x : Nat} (seen : x ∈ vertices (lifted es)) :
    ∃ v ∈ vertices es,x = leftCopy v ∨ x = rightCopy v := by
  obtain ⟨f,hf,endpoint⟩ := vertices_iff.mp seen
  obtain ⟨e,he,listed⟩ := List.mem_flatMap.mp hf
  have a : e.1 ∈ vertices es := vertices_iff.mpr ⟨e,he,Or.inl rfl⟩
  have b : e.2 ∈ vertices es := vertices_iff.mpr ⟨e,he,Or.inr rfl⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
  rcases listed with rfl | rfl <;> rcases endpoint with equal | equal
  · exact ⟨e.1,a,Or.inl equal⟩
  · exact ⟨e.2,b,Or.inr equal⟩
  · exact ⟨e.2,b,Or.inl equal⟩
  · exact ⟨e.1,a,Or.inr equal⟩

theorem cover_pack {es : Edges} {s : Finset Nat} (inside : s ⊆ (vertices (lifted es)).toFinset) :
    packed (leftSet es s) (rightSet es s) = s := by
  ext x
  constructor
  · simp only [packed,Finset.mem_union,Finset.mem_image,leftSet,rightSet,Finset.mem_filter]
    rintro ((⟨u,⟨_,hit⟩,rfl⟩) | (⟨u,⟨_,hit⟩,rfl⟩)) <;> exact hit
  · intro hx
    obtain ⟨v,hv,eq⟩ := lifted_name (List.mem_toFinset.mp (inside hx))
    rcases eq with rfl | rfl
    · exact left_mem.mpr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv,hx⟩)
    · exact right_mem.mpr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv,hx⟩)

theorem profile_card {es : Edges} {s : Finset Nat} (inside : s ⊆ (vertices (lifted es)).toFinset) :
    s.card = (either es s).card+(both es s).card := by
  change s.card = (leftSet es s ∪ rightSet es s).card+(leftSet es s ∩ rightSet es s).card
  rw [Finset.card_union_add_card_inter (leftSet es s) (rightSet es s),← packed_card,cover_pack inside]

private theorem either_in {es : Edges} {s : Finset Nat} :
    either es s ⊆ (vertices es).toFinset :=
  Finset.union_subset (fun _ h => (Finset.mem_filter.mp h).1) (fun _ h => (Finset.mem_filter.mp h).1)

private theorem both_in {es : Edges} {s : Finset Nat} : both es s ⊆ either es s := by
  intro v h
  exact Finset.mem_union_left _ (Finset.mem_inter.mp h).1

theorem missing_forces {es : Edges} {s : Finset Nat}
    (inside : s ⊆ (vertices (lifted es)).toFinset) (hit : edgeCover (lifted es) s) {e : Nat × Nat}
    (edge : e ∈ es) :
    (e.1 ∉ either es s → e.2 ∈ both es s) ∧ (e.2 ∉ either es s → e.1 ∈ both es s) := by
  rw [← cover_pack inside] at hit
  obtain ⟨forward,reverse⟩ := packed_cover.mp hit e edge
  exact ⟨fun h => Finset.mem_inter.mpr
      ⟨reverse.resolve_right (fun r => h (Finset.mem_union_right _ r)),
       forward.resolve_left (fun l => h (Finset.mem_union_left _ l))⟩,
    fun h => Finset.mem_inter.mpr
      ⟨forward.resolve_right (fun r => h (Finset.mem_union_right _ r)),
       reverse.resolve_left (fun l => h (Finset.mem_union_left _ l))⟩⟩

structure Optimal (es : Edges) (s : Finset Nat) : Prop where
  inside : s ⊆ (vertices (lifted es)).toFinset
  hits : edgeCover (lifted es) s
  optimal : ∀ t : Finset Nat,edgeCover (lifted es) t → s.card ≤ t.card

theorem recovered_optimal (es : Edges) : Optimal es (MatchingCover.recover (lifted es)).toFinset := by
  obtain ⟨unique,inside,hit,best⟩ := MatchingCover.recover_size (lifted_bipartite es)
  refine ⟨fun _ mem => List.mem_toFinset.mpr (inside (List.mem_toFinset.mp mem)),hit,?_⟩
  rw [List.toFinset_card_of_nodup unique]
  exact best.2

theorem lower_bound {es : Edges} {s : Finset Nat} (best : Optimal es s)
    {t : Finset Nat} (cover : edgeCover es t) : s.card ≤ 2*t.card := by
  have hits : edgeCover (lifted es) (packed t t) :=
    packed_cover.mpr (fun e he => ⟨cover e he,(cover e he).symm⟩)
  have lower := best.optimal _ hits
  rw [packed_card] at lower
  omega

theorem persistence_count {es : Edges} {s : Finset Nat} (best : Optimal es s)
    {t : Finset Nat} (cover : edgeCover es t) :
    (both es s).card ≤ (t ∩ both es s).card+(t \ either es s).card := by
  let full := both es s
  let possible := either es s
  let active := t ∩ (vertices es).toFinset
  let newLeft := possible ∪ active
  let newRight := full ∩ active
  have admits (e : Nat × Nat) (he : e ∈ es) :
      (e.1 ∈ newLeft ∨ e.2 ∈ newRight) ∧ (e.2 ∈ newLeft ∨ e.1 ∈ newRight) := by
    have localStep (x y : Nat) (present : x ∈ vertices es) (second : y ∈ vertices es)
        (covered : x ∈ t ∨ y ∈ t) (forced : x ∉ possible → y ∈ full) :
        x ∈ newLeft ∨ y ∈ newRight := by
      by_cases has : x ∈ newLeft
      · exact Or.inl has
      · have np : x ∉ possible := fun mem => has (Finset.mem_union_left _ mem)
        have nt : x ∉ t := fun mem => has
          (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨mem,List.mem_toFinset.mpr present⟩))
        exact Or.inr (Finset.mem_inter.mpr ⟨forced np,
          Finset.mem_inter.mpr ⟨covered.resolve_left nt,List.mem_toFinset.mpr second⟩⟩)
    have a : e.1 ∈ vertices es := vertices_iff.mpr ⟨e,he,Or.inl rfl⟩
    have b : e.2 ∈ vertices es := vertices_iff.mpr ⟨e,he,Or.inr rfl⟩
    have ⟨first,last⟩ := missing_forces best.inside best.hits he
    exact ⟨localStep _ _ a b (cover e he) first,localStep _ _ b a (cover e he).symm last⟩
  have compare := best.optimal _ (packed_cover.mpr admits)
  rw [packed_card,profile_card best.inside] at compare
  have left : newLeft.card ≤ possible.card+(t \ possible).card := by
    have eq : newLeft = possible ∪ (active \ possible) := by
      ext v; by_cases h : v ∈ possible <;> simp [newLeft,Finset.mem_union,h]
    have sub : active \ possible ⊆ t \ possible := by
      intro v h
      obtain ⟨fromBoth,excluded⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp fromBoth).1,excluded⟩
    rw [eq]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_le_card sub) _)
  have right : newRight.card ≤ (t ∩ full).card := by
    apply Finset.card_le_card
    intro v h
    obtain ⟨hf,ha⟩ := Finset.mem_inter.mp h
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1,hf⟩
  change possible.card+full.card ≤ newLeft.card+newRight.card at compare
  change full.card ≤ (t ∩ full).card+(t \ possible).card
  omega

def pins (es : Edges) (cover : List Nat) : List Nat :=
  (vertices es).filter fun v => cover.contains (leftCopy v) && cover.contains (rightCopy v)

theorem pins_set (es : Edges) (cover : List Nat) :
    (pins es cover).toFinset = both es cover.toFinset := by
  ext v
  simp [pins,both,leftSet,rightSet,Bool.and_eq_true]
  tauto

theorem persistent_exact {es : Edges} {cover : List Nat} {n : Nat}
    (best : Optimal es cover.toFinset) (rest : Exact (drop es (pins es cover)) n) :
    Exact es ((pins es cover).length+n) := by
  let full := both es cover.toFinset
  let possible := either es cover.toFinset
  let selected := pins es cover
  have source : selected ⊆ vertices es := fun _ h => (List.mem_filter.mp h).1
  have unique : selected.Nodup := (List.nodup_dedup _).filter _
  have eq : selected.toFinset = full := pins_set es cover
  have card : full.card = selected.length := eq ▸ List.toFinset_card_of_nodup unique
  obtain ⟨⟨s,legal,_,covered,cost⟩,_⟩ := Pivot.force_exact unique source rest
  refine ⟨⟨s,legal,covered,cost⟩,fun t hit => ?_⟩
  let kept := (t ∩ possible) \ full
  have reduced : edgeCover (drop es selected) kept := by
    intro e he
    obtain ⟨old,a,b⟩ := drop_iff.mp he
    have left : e.1 ∉ full := fun h => a (List.mem_toFinset.mp (eq.symm ▸ h))
    have right : e.2 ∉ full := fun h => b (List.mem_toFinset.mp (eq.symm ▸ h))
    obtain ⟨forward,reverse⟩ := missing_forces best.inside best.hits old
    have p₁ : e.1 ∈ possible := Classical.not_not.mp fun h => right (forward h)
    have p₂ : e.2 ∈ possible := Classical.not_not.mp fun h => left (reverse h)
    exact (hit _ old).imp
      (fun h => Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h,p₁⟩,left⟩)
      (fun h => Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h,p₂⟩,right⟩)
  have bound := rest.2 _ reduced
  have charge := persistence_count best hit
  change full.card ≤ (t ∩ full).card+(t \ possible).card at charge
  have inter : (t ∩ possible) ∩ full = t ∩ full := by
    ext x
    simp only [Finset.mem_inter]
    exact ⟨fun ⟨⟨ht,_⟩,hf⟩ => ⟨ht,hf⟩,fun ⟨ht,hf⟩ => ⟨⟨ht,both_in hf⟩,hf⟩⟩
  have first := Finset.card_sdiff_add_card_inter (t ∩ possible) full
  rw [inter] at first
  have second := Finset.card_sdiff_add_card_inter t possible
  change kept.card+(t ∩ full).card = (t ∩ possible).card at first
  change selected.length+n ≤ t.card
  omega

theorem residual_bound {es : Edges} {cover : List Nat} {n : Nat}
    (best : Optimal es cover.toFinset) (rest : Exact (drop es (pins es cover)) n) :
    (vertices (drop es (pins es cover))).length ≤ 2*n := by
  let s := cover.toFinset
  let selected := pins es cover
  have pinsEq : selected.toFinset = both es s := pins_set es cover
  have fullCard : (both es s).card = selected.length := by
    rw [← pinsEq]
    exact List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _)
  have remaining : (vertices (drop es selected)).toFinset ⊆ either es s \ both es s := by
    intro v hv
    obtain ⟨e,he,side⟩ := vertices_iff.mp (List.mem_toFinset.mp hv)
    obtain ⟨original,left,right⟩ := drop_iff.mp he
    have a : e.1 ∉ both es s := fun h => left (List.mem_toFinset.mp (pinsEq.symm ▸ h))
    have b : e.2 ∉ both es s := fun h => right (List.mem_toFinset.mp (pinsEq.symm ▸ h))
    obtain ⟨forward,reverse⟩ := missing_forces best.inside best.hits original
    rcases side with h | h
    · exact h.symm ▸ Finset.mem_sdiff.mpr ⟨Classical.not_not.mp (fun miss => b (forward miss)),a⟩
    · exact h.symm ▸ Finset.mem_sdiff.mpr ⟨Classical.not_not.mp (fun miss => a (reverse miss)),b⟩
  have count := Finset.card_le_card remaining
  have nodup : (vertices (drop es selected)).Nodup := List.nodup_dedup _
  rw [List.toFinset_card_of_nodup nodup] at count
  have partition := Finset.card_sdiff_add_card_inter (either es s) (both es s)
  have inter : either es s ∩ both es s = both es s := Finset.inter_eq_right.mpr both_in
  rw [inter,fullCard] at partition
  obtain ⟨t,_,hit,size⟩ := (persistent_exact best rest).1
  have lower := lower_bound best hit
  rw [profile_card best.inside,fullCard,size] at lower
  change (either es s).card+selected.length ≤ 2*(selected.length+n) at lower
  change (vertices (drop es selected)).length ≤ 2*n
  omega

open Leaves.Closure (Packet)

def extra (es : Edges) : Option Packet :=
  let selected := pins es (MatchingCover.recover (lifted es))
  if selected.isEmpty then none else some (drop es selected,selected.length)

theorem extra_rule {es : Edges} {q : Packet} (answer : extra es = some q) :
    Leaves.Closure.Joint.Rule es q := by
  let selected := pins es (MatchingCover.recover (lifted es))
  change (if selected.isEmpty then none else some (drop es selected,selected.length)) = some q at answer
  by_cases empty : selected.isEmpty
  · simp [empty] at answer
  · simp [empty] at answer
    subst q
    have source : selected ⊆ vertices es := fun _ h => (List.mem_filter.mp h).1
    have unique : selected.Nodup := (List.nodup_dedup _).filter _
    have remaining {v : Nat} (hv : v ∈ vertices (drop es selected)) :
        v ∈ vertices es ∧ v ∉ selected := by
      obtain ⟨e,he,side⟩ := vertices_iff.mp hv
      obtain ⟨old,left,right⟩ := drop_iff.mp he
      exact ⟨vertices_iff.mpr ⟨e,old,side⟩,side.elim (fun h => h.symm ▸ left) (fun h => h.symm ▸ right)⟩
    refine ⟨List.length_filter_le _ _,fun _ h => (remaining h).1,?_,?_,
      persistent_exact (recovered_optimal es)⟩
    · let a := (vertices (drop es selected)).toFinset
      let b := selected.toFinset
      have disjoint : Disjoint a b := Finset.disjoint_left.mpr
        (fun _ h j => (remaining (List.mem_toFinset.mp h)).2 (List.mem_toFinset.mp j))
      have sub : a ∪ b ⊆ (vertices es).toFinset := Finset.union_subset
        (fun _ h => List.mem_toFinset.mpr (remaining (List.mem_toFinset.mp h)).1)
        (fun _ h => List.mem_toFinset.mpr (source (List.mem_toFinset.mp h)))
      have charge := Finset.card_le_card sub
      rw [Finset.card_union_of_disjoint disjoint] at charge
      have card (g : Edges) : (vertices g).toFinset.card = (vertices g).length :=
        List.toFinset_card_of_nodup (List.nodup_dedup _)
      simpa only [a,b,card,List.toFinset_card_of_nodup unique] using charge
    · apply List.length_pos_iff.mpr
      intro h
      exact empty (by simp [h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover
