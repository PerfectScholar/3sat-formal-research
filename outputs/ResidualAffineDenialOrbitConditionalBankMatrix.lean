import ResidualAffineDenialOrbitOrderedOverlap

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.OrderedOverlap

def pairCoversAt (m : Matrix) (j i : Nat) : Bool :=
  decide (m.1 + pair m j i ≤ loss m j + loss m i)

def pairCovers (m : Matrix) : Bool :=
  (List.range m.2.1.length).any fun j => (List.range j).any (pairCoversAt m j)

def covers (m : Matrix) : Bool := (tally m == some false) || pairCovers m

section
variable {X : Type} [DecidableEq X]

theorem pairCoversAt_exact {m : Matrix} {d : Nat} {w : Finset X} {e : Nat → Finset X}
    (h : Measures m d w e) {j i : Nat} (hj : j < m.2.1.length) (hi : i < j) :
    pairCoversAt m j i = true ↔ w ⊆ e j ∪ e i := by
  have unionCount := congrArg (d * ·) (Finset.card_union_add_card_inter (e j) (e i))
  rw [Nat.mul_add,Nat.mul_add,h.double j hj i hi,h.single j hj,h.single i (hi.trans hj),
    ← Nat.add_mul] at unionCount
  have num : pairCoversAt m j i = true ↔ w.card ≤ (e j ∪ e i).card := by
    unfold pairCoversAt
    rw [decide_eq_true_eq,← Nat.mul_le_mul_right_iff h.live,Nat.add_mul,← h.capacity,← unionCount,
      Nat.add_le_add_iff_right,Nat.mul_le_mul_left_iff h.positive]
  rw [num]
  have sub : e j ∪ e i ⊆ w := Finset.union_subset (h.subset j hj) (h.subset i (hi.trans hj))
  exact ⟨fun n => (Finset.eq_of_subset_of_card_le sub n).ge,Finset.card_le_card⟩

theorem covers_sound {m : Matrix} {d : Nat} {w : Finset X} {e : Nat → Finset X}
    (h : Measures m d w e) (yes : covers m = true) :
    ∀ a ∈ w, ∃ i < m.2.1.length, a ∈ e i := by
  intro a ha
  classical
  rcases Bool.or_eq_true_iff.mp yes with all | two
  · have verdict : tally m = some false := beq_iff_eq.mp all
    by_contra gap
    push Not at gap
    exact Bool.false_ne_true ((tally_exact h verdict).mpr ⟨a,ha,gap⟩)
  · obtain ⟨j,hj,hⱼ⟩ := List.any_eq_true.mp two
    obtain ⟨i,hi,hit⟩ := List.any_eq_true.mp hⱼ
    have jRange := List.mem_range.mp hj
    have before := List.mem_range.mp hi
    rcases Finset.mem_union.mp ((pairCoversAt_exact h jRange before).mp hit ha) with atJ | atI
    · exact ⟨j,jRange,atJ⟩
    · exact ⟨i,before.trans jRange,atI⟩

theorem covers_of_pair {m : Matrix} {d : Nat} {w : Finset X} {e : Nat → Finset X}
    (h : Measures m d w e) {j i : Nat} (hj : j < m.2.1.length) (hi : i < j)
    (fills : w ⊆ e j ∪ e i) : covers m = true := by
  have both := (pairCoversAt_exact h hj hi).mpr fills
  have inner : (List.range j).any (pairCoversAt m j) = true :=
    List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,both⟩
  have outer : pairCovers m = true := List.any_eq_true.mpr ⟨j,List.mem_range.mpr hj,inner⟩
  exact Bool.or_eq_true_iff.mpr (Or.inr outer)

end

#print axioms pairCoversAt_exact
#print axioms covers_sound
#print axioms covers_of_pair
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.OrderedOverlap
