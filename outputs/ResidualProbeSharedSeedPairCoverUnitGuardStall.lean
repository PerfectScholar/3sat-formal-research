import ResidualProbeSharedSeedPairCoverTriangleFreeHardNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.UnitGuardStall

open TwinQuotient (WeightedQuery weightedWithin)

structure GuardShape (n : Nat) (g : Edges) : Prop where
  matching : ∀ x < n, (x,n+x) ∈ g
  separated : ∀ e ∈ g, n ≤ e.1 → n ≤ e.2 → 2*n ≤ e.1 ∧ 2*n ≤ e.2

theorem matching_payment {n : Nat} {g : Edges} {s : Finset Nat}
    (shape : GuardShape n g) (hit : edgeCover g s) :
    ∃ paid : Finset Nat, paid ⊆ s ∧ (∀ x ∈ paid, x < 2*n) ∧ paid.card = n := by
  let choose := fun x : Nat => if x ∈ s then x else n+x
  let paid := (Finset.range n).image choose
  have injective : Set.InjOn choose (↑(Finset.range n) : Set Nat) := by
    intro a ha b hb same
    have aa := Finset.mem_range.mp ha
    have bb := Finset.mem_range.mp hb
    unfold choose at same
    split at same <;> split at same <;> omega
  refine ⟨paid,?_,?_,by rw [Finset.card_image_of_injOn injective,Finset.card_range]⟩
  · intro y hy
    obtain ⟨x,live,rfl⟩ := Finset.mem_image.mp hy
    have required := hit (x,n+x) (shape.matching x (Finset.mem_range.mp live))
    unfold choose
    split
    · assumption
    · exact required.resolve_left ‹x ∉ s›
  · intro y hy
    obtain ⟨x,live,rfl⟩ := Finset.mem_image.mp hy
    have small := Finset.mem_range.mp live
    unfold choose
    split <;> omega

theorem reserve_exact {n : Nat} {g : Edges} (shape : GuardShape n g) (b : Nat) :
    DoubleCover.Tie.FixedPoint.within (g,b+n) ↔
      DoubleCover.Tie.FixedPoint.within (Pivot.drop g (List.range n),b) := by
  constructor
  · rintro ⟨s,hit,budget⟩
    obtain ⟨paid,inside,low,count⟩ := matching_payment shape hit
    let kept := s.filter (fun v => 2*n ≤ v)
    have apart : Disjoint paid kept := by
      apply Finset.disjoint_left.mpr
      intro x hx hk
      exact Nat.not_le_of_gt (low x hx) (Finset.mem_filter.mp hk).2
    have keptInside : kept ⊆ s := Finset.filter_subset _ _
    have charged := Finset.card_le_card (Finset.union_subset inside keptInside)
    rw [Finset.card_union_of_disjoint apart,count] at charged
    refine ⟨kept,?_,?_⟩
    · intro e he
      obtain ⟨present,left,right⟩ := Pivot.drop_iff.mp he
      have lanes := shape.separated e present
        (Nat.le_of_not_gt fun small => left (List.mem_range.mpr small))
        (Nat.le_of_not_gt fun small => right (List.mem_range.mpr small))
      exact (hit e present).imp
        (fun hl => Finset.mem_filter.mpr ⟨hl,lanes.1⟩)
        (fun hr => Finset.mem_filter.mpr ⟨hr,lanes.2⟩)
    · change s.card ≤ b+n at budget
      change kept.card ≤ b
      omega
  · rintro ⟨s,hit,budget⟩
    refine ⟨Finset.range n ∪ s,?_,?_⟩
    · intro e he
      by_cases left : e.1 ∈ List.range n
      · exact .inl (Finset.mem_union_left _ (Finset.mem_range.mpr (List.mem_range.mp left)))
      · by_cases right : e.2 ∈ List.range n
        · exact .inr (Finset.mem_union_left _ (Finset.mem_range.mpr (List.mem_range.mp right)))
        · exact (hit e (Pivot.drop_iff.mpr ⟨he,left,right⟩)).imp
            (Finset.mem_union_right _) (Finset.mem_union_right _)
    · change (Finset.range n ∪ s).card ≤ b+n
      have cost := Finset.card_union_le (Finset.range n) s
      rw [Finset.card_range] at cost
      change s.card ≤ b at budget
      omega

theorem padded_shape (width : Nat) (g : Edges) :
    GuardShape (FixedPadding.size width) (FixedPadding.graph width g) := by
  refine ⟨fun _ small => FixedPadding.guard_edge small,?_⟩
  intro e present left _
  rcases FixedPadding.mem_graph.mp present with ⟨p,_,rfl⟩ | ⟨i,hi,arm⟩ | ⟨x,hx,rfl⟩ | ⟨h,hh,x,_,rfl⟩
  · exact ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  · exact (Nat.not_lt_of_ge left
      (FixedPadding.arm_scope hi (RookInducedClaw.edge_names arm).1).2).elim
  · exact (Nat.not_lt_of_ge left hx).elim
  · exact (Nat.not_lt_of_ge left (hh.trans_le (FixedPadding.hub_le_size width))).elim

theorem shifted_exact (width : Nat) (q : FixedPadding.Query) :
    DoubleCover.Tie.FixedPoint.within (FixedPadding.shifted width q.1,q.2) ↔
      DoubleCover.Tie.FixedPoint.within q := by
  constructor
  · rintro ⟨s,hit,budget⟩
    let pull := fun x : Nat => x - 2*FixedPadding.size width
    refine ⟨s.image pull,?_,Finset.card_image_le.trans budget⟩
    intro e he
    have old (x : Nat) : pull (FixedPadding.lift width x) = x := by
      simp [pull,FixedPadding.lift]
    have covered := hit (FixedPadding.lift width e.1,FixedPadding.lift width e.2)
      (List.mem_map_of_mem he)
    exact covered.imp (fun selected => Finset.mem_image.mpr ⟨_,selected,old _⟩)
      (fun selected => Finset.mem_image.mpr ⟨_,selected,old _⟩)
  · rintro ⟨s,hit,budget⟩
    refine ⟨s.image (FixedPadding.lift width),?_,Finset.card_image_le.trans budget⟩
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact (hit p hp).imp (Finset.mem_image_of_mem _) (Finset.mem_image_of_mem _)

def pad (width : Nat) (q : FixedPadding.Query) : WeightedQuery :=
  TriangleFreeHard.unitQuery (FixedPadding.graph width q.1,q.2+FixedPadding.size width)

theorem pad_exact (width : Nat) (q : FixedPadding.Query) :
    weightedWithin (pad width q) ↔ DoubleCover.Tie.FixedPoint.within q := by
  rw [pad,TriangleFreeHard.unit_exact,reserve_exact (padded_shape width q.1) q.2,
    FixedPadding.drop_cheap (fun _ => List.mem_range)]
  exact shifted_exact width q

theorem active_unit (width : Nat) (q : FixedPadding.Query) {x : Nat}
    (live : x ∈ vertices (pad width q).1.1) : TwinQuotient.readWeight (pad width q).1.2 x = 1 :=
  TriangleFreeHard.unit_weight live

theorem size_formula (width : Nat) : FixedPadding.size width = 5*width+9 := by
  simp [FixedPadding.size,FixedPadding.center,FixedPadding.hubCount,FixedPadding.armCount]
  omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.UnitGuardStall
