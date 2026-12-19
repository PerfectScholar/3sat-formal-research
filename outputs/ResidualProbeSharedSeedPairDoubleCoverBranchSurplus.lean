import ResidualProbeSharedSeedPairDoubleCoverBranchCost

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch

open Pivot (drop neighbors)
open Tie.FixedPoint (Adjoins)

theorem neighbors_active (g : Edges) (v : Nat) : neighbors g v ⊆ vertices g :=
  fun _ h => (Pivot.neighbors_iff.mp h).elim
    (fun edge => vertices_iff.mpr ⟨_,edge,.inr rfl⟩) (fun edge => vertices_iff.mpr ⟨_,edge,.inl rfl⟩)

theorem absent_after_omission (g : Edges) (v : Nat) : v ∉ vertices (drop g (neighbors g v)) := by
  intro live
  obtain ⟨e,found,side⟩ := vertices_iff.mp live
  obtain ⟨old,left,right⟩ := Pivot.drop_iff.mp found
  rcases side with rfl | rfl
  · exact right (Pivot.neighbors_iff.mpr (.inl old))
  · exact left (Pivot.neighbors_iff.mpr (.inr old))

theorem surplus_of_omitted_cover {g : Edges} {s : Nat} {t : Finset Nat} {v : Nat}
    (margin : SurplusAtLeast g s) (valid : t ⊆ (vertices (lifted g)).toFinset)
    (cover : edgeCover (lifted g) t) (live : v ∈ vertices g) (omitted : v ∉ either g t) :
    (vertices g).length+s ≤ t.card := by
  let V := (vertices g).toFinset
  let used := either g t
  let i := V \ used
  let h := both g t
  have usedIn : used ⊆ V := Finset.union_subset
    (fun _ x => (Finset.mem_filter.mp x).1) (fun _ x => (Finset.mem_filter.mp x).1)
  have hUsed : h ⊆ used := fun _ hx => Finset.mem_union_left _ (Finset.mem_inter.mp hx).1
  have amount : i.card+s ≤ h.card := by
    apply margin ⟨v,Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr live,omitted⟩⟩
      Finset.sdiff_subset (hUsed.trans usedIn)
    · exact Finset.disjoint_left.mpr (fun _ hi hh => (Finset.mem_sdiff.mp hi).2 (hUsed hh))
    · intro e he
      obtain ⟨left,right⟩ := missing_forces valid cover he
      exact ⟨fun hi => left (Finset.mem_sdiff.mp hi).2,fun hi => right (Finset.mem_sdiff.mp hi).2⟩
  have partition := Finset.card_sdiff_add_card_inter V used
  rw [Finset.inter_eq_right.mpr usedIn] at partition
  have count : V.card = (vertices g).length := List.toFinset_card_of_nodup (List.nodup_dedup _)
  have cost : t.card = used.card+h.card := profile_card valid
  change i.card+used.card = V.card at partition
  omega

theorem omission_exact {g : Edges} {v : Nat} (noLoop : (v,v) ∉ g) :
    (∃ t : Finset Nat, t ⊆ (vertices (lifted g)).toFinset ∧ edgeCover (lifted g) t ∧
      v ∉ either g t ∧ t.card = paidRelaxation g (neighbors g v)) ∧
    ∀ t : Finset Nat, t ⊆ (vertices (lifted g)).toFinset → edgeCover (lifted g) t →
      v ∉ either g t → paidRelaxation g (neighbors g v) ≤ t.card := by
  obtain ⟨t,legal,hit,size,_,absent⟩ := extend_relaxation (Pivot.neighbors_nodup g v) (neighbors_active g v)
  have h : v ∉ neighbors g v := fun hx => (Pivot.neighbors_iff.mp hx).elim noLoop noLoop
  refine ⟨⟨t,legal,hit,absent v h (absent_after_omission g v),size⟩,?_⟩
  intro cover inside covers omitted
  apply paid_relaxation_lower (Pivot.neighbors_nodup g v) covers
  intro x hx
  rcases Pivot.neighbors_iff.mp (List.mem_toFinset.mp hx) with left | right
  · exact (missing_forces inside covers left).1 omitted
  · exact (missing_forces inside covers right).2 omitted

theorem omission_has_margin {g : Edges} {s v : Nat} (margin : SurplusAtLeast g s)
    (live : v ∈ vertices g) (noLoop : (v,v) ∉ g) :
    (vertices g).length+s ≤ paidRelaxation g (neighbors g v) := by
  obtain ⟨t,legal,hit,absent,size⟩ := (omission_exact noLoop).1
  rw [← size]
  exact surplus_of_omitted_cover margin legal hit live absent

theorem margin_from_omissions {g : Edges} {s : Nat}
    (checks : ∀ v ∈ vertices g, (v,v) ∉ g → (vertices g).length+s ≤ paidRelaxation g (neighbors g v)) :
    SurplusAtLeast g s := by
  intro i h nonempty iIn hIn separate edges
  let V := (vertices g).toFinset
  let left := V \ i
  let t := packed left h
  obtain ⟨v,hv⟩ := nonempty
  have vLive := List.mem_toFinset.mp (iIn hv)
  have vNoLoop (loop : (v,v) ∈ g) : False :=
    Finset.disjoint_left.mp separate hv ((edges (v,v) loop).1 hv)
  have omitted : v ∉ either g t := by
    intro found
    rcases Finset.mem_union.mp found with l | r
    · exact (Finset.mem_sdiff.mp (left_mem.mp (Finset.mem_filter.mp l).2)).2 hv
    · exact Finset.disjoint_left.mp separate hv (right_mem.mp (Finset.mem_filter.mp r).2)
  have hit : edgeCover (lifted g) t := by
    apply packed_cover.mpr
    intro e edge
    have responds (x y : Nat) (alive : x ∈ vertices g) (normal : x ∈ i → y ∈ h) : x ∈ left ∨ y ∈ h := by
      by_cases assigned : x ∈ i
      · exact .inr (normal assigned)
      · exact .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr alive,assigned⟩)
    have exactEdge := edges e edge
    exact ⟨responds _ _ (vertices_iff.mpr ⟨e,edge,.inl rfl⟩) exactEdge.1,
      responds _ _ (vertices_iff.mpr ⟨e,edge,.inr rfl⟩) exactEdge.2⟩
  have legal : t ⊆ (vertices (lifted g)).toFinset := Tie.tight_copies Finset.sdiff_subset hIn
  have upper := (omission_exact vNoLoop).2 t legal hit omitted
  have lower := checks v vLive vNoLoop
  have size : t.card = left.card+h.card := packed_card _ _
  have partition := Finset.card_sdiff_add_card_inter V i
  rw [Finset.inter_eq_right.mpr iIn] at partition
  have count : V.card = (vertices g).length := List.toFinset_card_of_nodup (List.nodup_dedup _)
  change left.card+i.card = V.card at partition
  omega

def marginCheck (g : Edges) (s : Nat) : Bool :=
  (vertices g).all fun v => g.contains (v,v) || decide ((vertices g).length+s ≤ paidRelaxation g (neighbors g v))

theorem margin_check_exact (g : Edges) (s : Nat) : marginCheck g s = true ↔ SurplusAtLeast g s := by
  simp only [marginCheck,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq]
  refine ⟨fun checks => margin_from_omissions (fun v live h => (checks v live).resolve_left h),?_⟩
  intro margin v live
  by_cases loop : (v,v) ∈ g
  · exact .inl loop
  · exact .inr (omission_has_margin margin live loop)

theorem checked_one_iff_fixed (g : Edges) : marginCheck g 1 = true ↔ Tie.pick g = none := by
  rw [margin_check_exact]
  constructor
  · intro surplus
    apply (Tie.pick_none_tight g).mpr
    rintro ⟨i,h,nonempty,iIn,hIn,separate,edges,small⟩
    have wide := surplus nonempty iIn hIn separate edges
    omega
  · exact surplus_one_of_fixed

theorem strict_paid_at_fixed {g : Edges} {pins : List Nat} (fixed : Tie.pick g = none)
    (unique : pins.Nodup) (live : pins ⊆ vertices g) (nonempty : pins ≠ []) :
    relaxation g < paidRelaxation g pins := by
  obtain ⟨t,legal,hit,cost,forced,_⟩ := extend_relaxation unique live
  have lower := (relaxation_exact g).2
  by_contra stalled
  have optimum : Optimal g t := ⟨legal,hit,fun r hr => (cost ▸ Nat.le_of_not_gt stalled).trans (lower r hr)⟩
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil pins nonempty
  have used := forced (List.mem_toFinset.mpr hv)
  simp [(Tie.pick_none g).mp fixed t optimum] at used

def slack (q : Tie.FixedPoint.Query) : Nat := 2*q.2-relaxation q.1

theorem viable_branch_slack {g : Edges} {pins : List Nat} {k s : Nat}
    (charge : pins.length ≤ k) (viable : relaxation (drop g pins) ≤ 2*(k-pins.length))
    (margin : relaxation g+s ≤ paidRelaxation g pins) :
    slack (drop g pins,k-pins.length)+s ≤ slack (g,k) := by
  unfold slack paidRelaxation at *
  dsimp only at *
  omega

theorem include_decreases_slack {g : Edges} {k v : Nat} (fixed : Tie.pick g = none)
    (live : v ∈ vertices g) (charge : 1 ≤ k) (viable : relaxation (drop g [v]) ≤ 2*(k-1)) :
    slack (drop g [v],k-1)+1 ≤ slack (g,k) := by
  have strict := strict_paid_at_fixed (pins := [v]) fixed (by simp) (by simpa) (by simp)
  exact viable_branch_slack (pins := [v]) charge viable (by omega)

theorem omit_decreases_slack {g : Edges} {k s v : Nat} (fixed : Tie.pick g = none)
    (margin : SurplusAtLeast g s) (live : v ∈ vertices g) (noLoop : (v,v) ∉ g)
    (charge : (neighbors g v).length ≤ k)
    (viable : relaxation (drop g (neighbors g v)) ≤ 2*(k-(neighbors g v).length)) :
    slack (drop g (neighbors g v),k-(neighbors g v).length)+s ≤ slack (g,k) := by
  apply viable_branch_slack charge viable
  rw [relaxation_at_fixed fixed]
  exact omission_has_margin margin live noLoop

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch
