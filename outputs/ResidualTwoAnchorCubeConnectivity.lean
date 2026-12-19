import ResidualTwoAnchorCube
import ResidualPortedLinearOnePort

namespace CanonicalResidual.TwoAnchorCube

open Cslib.Logic.PL Finset
open PortedLinearPadding.OnePort (Linked ConnectedAway Block capacity)

private def interior : Finset Nat := (Finset.range 27) \ {0,4}

def vertices (n : Nat) : Finset Nat :=
  ({0,4} : Finset Nat) ∪ ((Finset.range n ×ˢ interior).image (fun p => place p.1 p.2))

private theorem interior_mem {k : Nat} : k ∈ interior ↔ k < 27 ∧ k ≠ 0 ∧ k ≠ 4 := by
  simp [interior,not_or]

theorem mem_vertices {n : Nat} (positive : 0 < n) (v : Nat) :
    v ∈ vertices n ↔ v ∈ (table n).vars := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with anchor | rest
    · have hv : v = 0 ∨ v = 4 := by simpa using anchor
      rcases hv with rfl | rfl
      · simpa [place] using live positive (k := 0) (by decide)
      · simpa [place] using live positive (k := 4) (by decide)
    · obtain ⟨⟨i,j⟩,paired,rfl⟩ := Finset.mem_image.mp rest
      have parts := Finset.mem_product.mp paired
      exact live (Finset.mem_range.mp parts.1) (interior_mem.mp parts.2).1
  · intro h
    obtain ⟨i,hi,k,hk,rfl⟩ := var_origin h
    by_cases zero : k = 0
    · subst k
      exact Finset.mem_union_left _ (by simp [place])
    · by_cases four : k = 4
      · subst k
        exact Finset.mem_union_left _ (by simp [place])
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(i,k),Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,interior_mem.mpr ⟨hk,zero,four⟩⟩,rfl⟩)

theorem vertex_count (n : Nat) : (vertices n).card = 2 + n * 25 := by
  let locate : Nat × Nat → Nat := fun p => place p.1 p.2
  let pairs := Finset.range n ×ˢ interior
  have disjoint : Disjoint ({0,4} : Finset Nat) (pairs.image locate) := by
    rw [Finset.disjoint_left]
    intro k hk hp
    have anchor : k = 0 ∨ k = 4 := by simpa using hk
    obtain ⟨⟨i,j⟩,h,eq⟩ := Finset.mem_image.mp hp
    obtain ⟨_,hj⟩ := Finset.mem_product.mp h
    obtain ⟨_,zero,four⟩ := interior_mem.mp hj
    change place i j = k at eq
    simp only [place,zero,four,or_self,ite_false] at eq
    omega
  have inj : Set.InjOn locate (↑pairs : Set (Nat × Nat)) := by
    rintro ⟨i,v⟩ ha ⟨j,w⟩ hb same
    obtain ⟨hv,v0,v4⟩ := interior_mem.mp (Finset.mem_product.mp ha).2
    obtain ⟨hw,w0,w4⟩ := interior_mem.mp (Finset.mem_product.mp hb).2
    change place i v = place j w at same
    have modv := place_mod i hv
    have modw := place_mod j hw
    rw [same,modw] at modv
    change w = v at modv
    subst w
    simp only [place,v0,v4,or_self,ite_false] at same
    exact Prod.ext (by omega) rfl
  change (({0,4} : Finset Nat) ∪ pairs.image locate).card = _
  rw [Finset.card_union_of_disjoint disjoint,Finset.card_image_of_injOn inj,
    show ({0,4} : Finset Nat).card = 2 from by decide +kernel]
  rw [Finset.card_product,Finset.card_range,show interior.card = 25 from by decide +kernel]

private theorem edge_in_copy {n i v w : Nat} (hi : i < n) (h : PortedCube.Linked v w) :
    Linked (table n) (place i v) (place i w) := by
  obtain ⟨r,hr,b,c,hl,hl'⟩ := h
  exact ⟨_,local_row hi hr,b,c,List.mem_map_of_mem (f := Prod.map (place i) id) hl,
    List.mem_map_of_mem (f := Prod.map (place i) id) hl'⟩

private theorem copy_reaches {n i hole origin target : Nat}
    (hi : i < n) (hs : origin < 27) (ht : target < 27)
    (fromOff : place i origin ≠ hole) (toOff : place i target ≠ hole)
    (pick : Nat → Prop) (found : pick (place i origin))
    (spread : ∀ v w, v ≠ hole → w ≠ hole → Linked (table n) v w → pick v → pick w) :
    pick (place i target) := by
  have chooseHole : ∃ d < 27, origin ≠ d ∧ target ≠ d ∧ ∀ v < 27, v ≠ d → place i v ≠ hole := by
    by_cases existsHere : ∃ d < 27, place i d = hole
    · obtain ⟨d,hd,eq⟩ := existsHere
      exact ⟨d,hd,fun h => fromOff (by simpa only [h] using eq),fun h => toOff (by simpa only [h] using eq),
        fun v _ ne same => ne (place_inj i (same.trans eq.symm))⟩
    · let d := if origin ≠ 0 ∧ target ≠ 0 then 0 else if origin ≠ 1 ∧ target ≠ 1 then 1 else 2
      have different : d < 27 ∧ origin ≠ d ∧ target ≠ d := by
        dsimp [d]
        split
        · simp_all
        · split
          · simp_all
          · omega
      exact ⟨d,different.1,different.2.1,different.2.2,fun v hv _ eq => existsHere ⟨v,hv,eq⟩⟩
  obtain ⟨d,hd,fromNe,toNe,avoids⟩ := chooseHole
  have move (v w : Nat) (offV : v ≠ d) (offW : w ≠ d) (h : PortedCube.Linked v w)
      (atV : pick (place i v)) : pick (place i w) := by
    obtain ⟨r,hr,b,c,hv,hw⟩ := h
    have vr := PortedCube.table_range (CNF.mem_vars.mpr ⟨r,hr,b,hv⟩)
    have wr := PortedCube.table_range (CNF.mem_vars.mpr ⟨r,hr,c,hw⟩)
    exact spread _ _ (avoids _ vr offV) (avoids _ wr offW)
      (edge_in_copy hi ⟨r,hr,b,c,hv,hw⟩) atV
  exact PortedCube.connected_away hd hs fromNe found move target ht toNe

theorem connected (n : Nat) : ConnectedAway (table n) := by
  intro hole seed live off pick start spread v liveV offV
  obtain ⟨i,hi,k,hk,rfl⟩ := var_origin live
  obtain ⟨j,hj,w,hw,rfl⟩ := var_origin liveV
  let shared := if hole = 0 then 4 else 0
  have offShared : shared ≠ hole := by by_cases h : hole = 0 <;> simp [shared,h,Ne.symm]
  have small : shared < 27 := by by_cases h : hole = 0 <;> simp [shared,h]
  have shared_label (a : Nat) : place a shared = shared := by
    by_cases h : hole = 0 <;> simp [shared,h,place]
  have onShared := copy_reaches hi hk small off (by rwa [shared_label]) pick start spread
  have fromShared : pick (place j shared) := by rwa [shared_label,← shared_label i]
  exact copy_reaches hj small hw (by rwa [shared_label]) offV pick fromShared spread

def block (n : Nat) (positive : 0 < n) : Block where
  stride := stride n
  rows := table n
  shape := template positive
  vertices := vertices n
  mem_vertices := mem_vertices positive
  connected := connected n
  model := model
  root_phase := root_phase
  phase_model := phase_model n

theorem block_capacity (n : Nat) (positive : 0 < n) : capacity (block n positive) = n * 25 + 1 := by
  change (vertices n).card - 1 = _
  rw [vertex_count]
  omega

end CanonicalResidual.TwoAnchorCube
