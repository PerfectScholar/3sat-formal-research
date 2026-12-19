import ResidualUniqueAutarkyBlocks

/-! The frequency obstruction uses pairwise distinct three-variable supports. -/
namespace CanonicalResidual.AutarkyProfile.UniqueBlocks

open Cslib.Logic.PL ScopePadding DistinctSupports SupportBlindReduction

theorem block_shape {f : CNF Nat} (shape : DistinctThree f) (i : Nat) :
    DistinctThree (block f i) := by
  rw [block_as_parity]
  apply PolarityChange.shape_formula
  apply autarkyPad_shape
  split
  · exact shape
  · simp [DistinctThree]

private theorem tagged_support {i w : Nat} {r : Clause Nat} :
    w ∈ support (r.relabel (tag i)) ↔ ∃ v ∈ support r, w = tag i v := by
  simp only [support_relabel,Finset.mem_image,eq_comm (a := w)]

private theorem boost_support (i v j : Nat) :
    support (boost i v j) = {tag i v,tag j 2,tag j 4} := by
  simp only [boost,support_triple]

private theorem boost_shape {i v j : Nat} (diff : j ≠ i) :
    (boost i v j).length = 3 ∧ (support (boost i v j)).card = 3 := by
  constructor
  · rfl
  · rw [boost_support,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
    · simp [Nat.pair_eq_pair]
    · simp [Nat.pair_eq_pair,Ne.symm diff]

private theorem cross_separate {k i v j : Nat} {r : Clause Nat} (diff : j ≠ i) :
    support (r.relabel (tag k)) ≠ support (boost i v j) := by
  intro same
  have target : tag i v ∈ support (r.relabel (tag k)) := by rw [same,boost_support]; simp
  have anchor : tag j 2 ∈ support (r.relabel (tag k)) := by rw [same,boost_support]; simp
  obtain ⟨a,_,ea⟩ := tagged_support.mp target
  obtain ⟨b,_,eb⟩ := tagged_support.mp anchor
  exact diff ((Nat.pair_eq_pair.mp eb).1.trans (Nat.pair_eq_pair.mp ea).1.symm)

private theorem boost_unique {i v j p w q : Nat}
    (two : v ≠ 2) (four : v ≠ 4) (wTwo : w ≠ 2)
    (same : support (boost i v j) = support (boost p w q)) :
    boost i v j = boost p w q := by
  have target : tag i v ∈ support (boost p w q) := same ▸ (by simp [boost_support])
  simp only [boost_support,Finset.mem_insert,Finset.mem_singleton,Nat.pair_eq_pair] at target
  obtain ⟨rfl,rfl⟩ : i = p ∧ v = w :=
    target.resolve_right (fun h => h.elim (fun e => two e.2) (fun e => four e.2))
  have anchor : tag j 2 ∈ support (boost i v q) := same ▸ (by simp [boost_support])
  simp only [boost_support,Finset.mem_insert,Finset.mem_singleton,Nat.pair_eq_pair] at anchor
  rcases anchor with h | h | h
  · exact (wTwo h.2.symm).elim
  · rw [h.1]
  · omega

theorem image_shape {f : CNF Nat} (shape : DistinctThree f) : DistinctThree (image f) := by
  constructor
  · intro r present
    rcases List.mem_append.mp (List.mem_dedup.mp present) with local_ | extra
    · obtain ⟨i,_,hr⟩ := List.mem_flatMap.mp local_
      exact (distinct_relabel _ (tag_injective i) _ (block_shape shape i)).1 r hr
    · obtain ⟨_,_,_,_,_,_,_,_,_,diff,rfl⟩ := boost_origin extra
      exact boost_shape diff
  · intro r hr s hs same
    rcases List.mem_append.mp (List.mem_dedup.mp hr) with first | first <;>
      rcases List.mem_append.mp (List.mem_dedup.mp hs) with second | second
    · obtain ⟨i,_,ri⟩ := List.mem_flatMap.mp first
      obtain ⟨j,_,sj⟩ := List.mem_flatMap.mp second
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ri
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp sj
      have nonempty : a ≠ [] := by
        have length := ((block_shape shape i).1 a ha).1
        intro h
        simp [h] at length
      obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ nonempty
      have name : l.1 ∈ support a := support_mem.mpr ⟨l,hl,rfl⟩
      have shared : tag i l.1 ∈ support (b.relabel (tag j)) :=
        same ▸ (tagged_support.mpr ⟨l.1,name,rfl⟩)
      obtain ⟨v,_,eq⟩ := tagged_support.mp shared
      obtain rfl := (Nat.pair_eq_pair.mp eq).1
      exact (distinct_relabel _ (tag_injective i) _ (block_shape shape i)).2 _ ri _ sj same
    · obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp first
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp inside
      obtain ⟨_,_,_,_,_,_,_,_,_,diff,rfl⟩ := boost_origin second
      exact (cross_separate diff same).elim
    · obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp second
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp inside
      obtain ⟨_,_,_,_,_,_,_,_,_,diff,rfl⟩ := boost_origin first
      exact (cross_separate diff same.symm).elim
    · obtain ⟨_,_,_,_,two,four,_,_,_,_,rfl⟩ := boost_origin first
      obtain ⟨_,_,_,_,wTwo,_,_,_,_,_,rfl⟩ := boost_origin second
      exact boost_unique two four wTwo same

end CanonicalResidual.AutarkyProfile.UniqueBlocks

#print axioms CanonicalResidual.AutarkyProfile.UniqueBlocks.image_shape
