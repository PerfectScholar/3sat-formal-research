import ResidualProbeSharedSeedPairDoubleCoverTieNative
import ResidualProbeSharedSeedPairPendantReduction

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch

open Pivot (Exact drop drop_iff neighbors)
open Tie.FixedPoint (Adjoins)

def relaxation (g : Edges) : Nat := (pairMinimum (lifted g)).getD 0

theorem relaxation_exact (g : Edges) : Exact (lifted g) (relaxation g) := by
  cases found : pairMinimum (lifted g) with
  | none => exact (((pair_minimum_none _).mp found) (lifted_bipartite g)).elim
  | some k =>
    unfold relaxation
    rw [found]
    exact pair_minimum_exact found

theorem relaxation_at_fixed {g : Edges} (fixed : Tie.pick g = none) :
    relaxation g = (vertices g).length := by
  have original := Tie.stalled_lifted_exact fixed
  have relaxed := relaxation_exact g
  obtain ⟨s,_,hitS,countS⟩ := original.1
  obtain ⟨t,_,hitT,countT⟩ := relaxed.1
  have count : (vertices g).toFinset.card = (vertices g).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  rw [← count]
  exact Nat.le_antisymm (countS ▸ relaxed.2 s hitS) (countT ▸ original.2 t hitT)

def SurplusAtLeast (g : Edges) (margin : Nat) : Prop :=
  ∀ ⦃i h : Finset Nat⦄, i.Nonempty → i ⊆ (vertices g).toFinset → h ⊆ (vertices g).toFinset →
    Disjoint i h → (∀ e ∈ g, (e.1 ∈ i → e.2 ∈ h) ∧ (e.2 ∈ i → e.1 ∈ h)) → i.card+margin ≤ h.card

theorem surplus_one_of_fixed {g : Edges} (fixed : Tie.pick g = none) : SurplusAtLeast g 1 := by
  intro i h live source target apart edges
  have noTight := (Tie.pick_none_tight g).mp fixed
  by_contra small
  exact noTight ⟨i,h,live,source,target,apart,edges,by omega⟩

theorem drop_vertex_names {g : Edges} {pins : List Nat} {v : Nat} (live : v ∈ vertices (drop g pins)) :
    v ∈ vertices g ∧ v ∉ pins := by
  obtain ⟨e,used,side⟩ := vertices_iff.mp live
  obtain ⟨old,left,right⟩ := drop_iff.mp used
  exact ⟨vertices_iff.mpr ⟨e,old,side⟩,side.elim (fun h => h.symm ▸ left) (fun h => h.symm ▸ right)⟩

private theorem included_in_lift {g h : Edges} (sub : g ⊆ h) : lifted g ⊆ lifted h := by
  intro f found
  obtain ⟨edge,he,side⟩ := List.mem_flatMap.mp found
  exact List.mem_flatMap.mpr ⟨edge,sub he,side⟩

def paidRelaxation (g : Edges) (pins : List Nat) : Nat :=
  2*pins.length+relaxation (drop g pins)

theorem extend_relaxation_from {g : Edges} {pins : List Nat} {t : Finset Nat} (unique : pins.Nodup)
    (valid : pins ⊆ vertices g) (legal : t ⊆ (vertices (lifted (drop g pins))).toFinset)
    (hit : edgeCover (lifted (drop g pins)) t) (size : t.card = relaxation (drop g pins)) :
    let s := packed pins.toFinset pins.toFinset ∪ t
    s ⊆ (vertices (lifted g)).toFinset ∧ edgeCover (lifted g) s ∧
      s.card = paidRelaxation g pins ∧ pins.toFinset ⊆ both g s ∧
      ∀ z, z ∉ pins → z ∉ vertices (drop g pins) → z ∉ either g s := by
  let h := drop g pins
  let paid := pins.toFinset
  let s := packed paid paid ∪ t
  have activeP : paid ⊆ (vertices g).toFinset := fun _ hz => List.mem_toFinset.mpr (valid (List.mem_toFinset.mp hz))
  have restSub : lifted h ⊆ lifted g := included_in_lift fun _ edge => (drop_iff.mp edge).1
  have sIn : s ⊆ (vertices (lifted g)).toFinset := Finset.union_subset
    (Tie.tight_copies activeP activeP)
    (fun _ hz => List.mem_toFinset.mpr (Pivot.vertices_mono restSub (List.mem_toFinset.mp (legal hz))))
  have all : edgeCover (lifted g) s := by
    intro f fIn
    obtain ⟨e,he,slots⟩ := List.mem_flatMap.mp fIn
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at slots
    by_cases left : e.1 ∈ paid
    · rcases slots with rfl | rfl
      · exact .inl (Finset.mem_union_left _ (left_mem.mpr left))
      · exact .inr (Finset.mem_union_left _ (right_mem.mpr left))
    by_cases right : e.2 ∈ paid
    · rcases slots with rfl | rfl
      · exact .inr (Finset.mem_union_left _ (right_mem.mpr right))
      · exact .inl (Finset.mem_union_left _ (left_mem.mpr right))
    have keep : e ∈ h := drop_iff.mpr ⟨he,fun l => left (List.mem_toFinset.mpr l),
      fun r => right (List.mem_toFinset.mpr r)⟩
    have res : f ∈ lifted h := List.mem_flatMap.mpr ⟨e,keep,by simpa using slots⟩
    exact (hit f res).imp (Finset.mem_union_right _) (Finset.mem_union_right _)
  refine ⟨sIn,all,?_,?_,?_⟩
  · have separate : Disjoint (packed paid paid) t := by
      apply Finset.disjoint_left.mpr
      intro x paidX inRest
      obtain ⟨v,live,side⟩ := lifted_name (List.mem_toFinset.mp (legal inRest))
      have notPaid := (drop_vertex_names live).2
      rcases side with rfl | rfl
      · exact notPaid (List.mem_toFinset.mp (left_mem.mp paidX))
      · exact notPaid (List.mem_toFinset.mp (right_mem.mp paidX))
    change (packed paid paid ∪ t).card = paidRelaxation g pins
    have count : paid.card = pins.length := List.toFinset_card_of_nodup unique
    rw [Finset.card_union_of_disjoint separate,packed_card,size,count]
    unfold paidRelaxation
    omega
  · intro v hv
    apply Tie.both_mem.mpr
    refine ⟨valid (List.mem_toFinset.mp hv),fun x used => ?_⟩
    have side : x = leftCopy v ∨ x = rightCopy v := by simpa [Tie.copies] using List.mem_toFinset.mp used
    rcases side with rfl | rfl
    · exact Finset.mem_union_left _ (left_mem.mpr hv)
    · exact Finset.mem_union_left _ (right_mem.mpr hv)
  · intro z zFree zGone used
    have unpaid : z ∉ paid := fun hz => zFree (List.mem_toFinset.mp hz)
    rcases Finset.mem_union.mp used with hin | hin
    · rcases Finset.mem_filter.mp hin with ⟨_,hc⟩
      rcases Finset.mem_union.mp hc with pl | rem
      · exact unpaid (left_mem.mp pl)
      · have selected : leftCopy z ∈ packed (leftSet h t) (rightSet h t) := by rwa [cover_pack legal]
        exact zGone (List.mem_toFinset.mp (Finset.mem_filter.mp (left_mem.mp selected)).1)
    · rcases Finset.mem_filter.mp hin with ⟨_,hc⟩
      rcases Finset.mem_union.mp hc with pl | rem
      · exact unpaid (right_mem.mp pl)
      · have selected : rightCopy z ∈ packed (leftSet h t) (rightSet h t) := by rwa [cover_pack legal]
        exact zGone (List.mem_toFinset.mp (Finset.mem_filter.mp (right_mem.mp selected)).1)

theorem extend_relaxation {g : Edges} {pins : List Nat} (unique : pins.Nodup)
    (valid : pins ⊆ vertices g) :
    ∃ s : Finset Nat, s ⊆ (vertices (lifted g)).toFinset ∧ edgeCover (lifted g) s ∧
      s.card = paidRelaxation g pins ∧ pins.toFinset ⊆ both g s ∧
      ∀ z, z ∉ pins → z ∉ vertices (drop g pins) → z ∉ either g s := by
  obtain ⟨t,legal,hit,size⟩ := (relaxation_exact (drop g pins)).1
  exact ⟨_,extend_relaxation_from unique valid legal hit size⟩

theorem paid_relaxation_lower {g : Edges} {pins : List Nat} (unique : pins.Nodup)
    {t : Finset Nat} (cover : edgeCover (lifted g) t) (mandatory : pins.toFinset ⊆ both g t) :
    paidRelaxation g pins ≤ t.card := by
  let h := drop g pins
  let paid := packed pins.toFinset pins.toFinset
  let rest := t \ paid
  have paidIn : paid ⊆ t := by
    intro v used
    simp only [paid,packed,Finset.mem_union,Finset.mem_image] at used
    rcases used with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
    · exact (Tie.both_mem.mp (mandatory hx)).2 (by simp [Tie.copies])
    · exact (Tie.both_mem.mp (mandatory hx)).2 (by simp [Tie.copies])
  have hit : edgeCover (lifted h) rest := by
    intro edge present
    have old := included_in_lift (fun _ h => (drop_iff.mp h).1) present
    have free {z : Nat} (seen : z ∈ vertices (lifted h)) : z ∉ paid := by
      intro used
      obtain ⟨x,hx,rfl | rfl⟩ := lifted_name seen
      · exact (drop_vertex_names hx).2 (List.mem_toFinset.mp (left_mem.mp used))
      · exact (drop_vertex_names hx).2 (List.mem_toFinset.mp (right_mem.mp used))
    exact (cover edge old).imp
      (fun v => Finset.mem_sdiff.mpr ⟨v,free (vertices_iff.mpr ⟨edge,present,.inl rfl⟩)⟩)
      (fun v => Finset.mem_sdiff.mpr ⟨v,free (vertices_iff.mpr ⟨edge,present,.inr rfl⟩)⟩)
  have less := (relaxation_exact h).2 rest hit
  have total := Finset.card_sdiff_add_card_inter t paid
  rw [Finset.inter_eq_right.mpr paidIn] at total
  have card : paid.card = 2*pins.length := by
    change (packed pins.toFinset pins.toFinset).card = _
    rw [packed_card,List.toFinset_card_of_nodup unique]
    omega
  change rest.card+paid.card = t.card at total
  change 2*pins.length+relaxation h ≤ t.card
  omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch
