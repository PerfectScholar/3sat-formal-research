import ResidualChoiceFrontierMajorityValueSplitSignedOrientationSignatures

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation

def atMostOneDifferent (n : Nat) : Form := (List.range n).flatMap fun i =>
  ((List.range n).filter fun j => i != j).map fun j => (0,i+1,j+1)

private theorem row_membership {n i j : Nat} (hi : i < n) (hj : j < n) (apart : i ≠ j) :
    (0,i+1,j+1) ∈ atMostOneDifferent n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr
    ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,bne_iff_ne.mpr apart⟩,rfl⟩⟩

private theorem row_indices {n : Nat} {r : Triple} (used : r ∈ atMostOneDifferent n) :
    ∃ i j,i < n ∧ j < n ∧ i ≠ j ∧ r = (0,i+1,j+1) := by
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp used
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact ⟨i,j,List.mem_range.mp hi,List.mem_range.mp (List.mem_filter.mp hj).1,
    bne_iff_ne.mp (List.mem_filter.mp hj).2,rfl⟩

private theorem seen_zero {n : Nat} (large : 2 ≤ n) : 0 ∈ visible (atMostOneDifferent n) :=
  (source_row_seen (row_membership (show 0 < n by omega) (show 1 < n by omega) (by decide))).1

private theorem seen_leaf {n i : Nat} (large : 2 ≤ n) (live : i < n) : i+1 ∈ visible (atMostOneDifferent n) := by
  let other := if i = 0 then 1 else 0
  have small : other < n := by by_cases h : i = 0 <;> simp [other,h] <;> omega
  have diff : i ≠ other := by by_cases h : i = 0 <;> simp [other,h]
  exact (source_row_seen (row_membership live small diff)).2.1

theorem atMostOneDifferent_visible {n : Nat} (large : 2 ≤ n) :
    (visible (atMostOneDifferent n)).toFinset = Finset.range (n+1) := by
  ext v
  rw [List.mem_toFinset,Finset.mem_range]
  constructor
  · intro lived
    obtain ⟨⟨x,y⟩,used,seen⟩ := List.mem_flatMap.mp lived
    obtain ⟨r,inRows,demand⟩ := List.mem_flatMap.mp used
    obtain ⟨i,j,hi,hj,_,rfl⟩ := row_indices inRows
    simp only [rowRequests,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at demand
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases demand with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases seen with rfl | rfl <;> omega
  · intro h
    cases v with
    | zero => exact seen_zero large
    | succ i => exact seen_leaf large (by omega)

private theorem single_different (n k : Nat) : Source (atMostOneDifferent n) (fun x => x == k+1) := by
  intro r used
  obtain ⟨i,j,_,_,apart,rfl⟩ := row_indices used
  by_cases same : i = k
  · have distinct : j ≠ k := fun h => apart (same.trans h.symm)
    exact .inr (by simp [distinct])
  · exact .inl (by simp [same])

private theorem witnessed_of_signature {s : Samples} {x y : Nat} (different : signature s x ≠ signature s y) :
    ∃ b ∈ s,b.contains x ≠ b.contains y := by
  classical
  by_contra misses
  apply different
  apply List.map_congr_left
  intro b on
  by_contra apart
  exact misses ⟨b,on,apart⟩

theorem atMostOneDifferent_sample_lower {n : Nat} (large : 2 ≤ n) {s : Samples}
    (valid : ConsistentSamples (atMostOneDifferent n) s) (separates : Separates (atMostOneDifferent n) s) :
    n ≤ s.length := by
  classical
  have available (i : Nat) (hi : i < n) : ∃ b ∈ s,b.contains 0 ≠ b.contains (i+1) := by
    apply witnessed_of_signature
    apply separates 0 (seen_zero large) (i+1) (seen_leaf large hi)
    refine ⟨fun x => x == i+1,single_different n i,?_⟩
    simp
  let pick (i : Nat) := if hi : i < n then Classical.choose (available i hi) else []
  have chosen (i : Nat) (hi : i < n) : pick i ∈ s ∧ (pick i).contains 0 ≠ (pick i).contains (i+1) := by
    simpa [pick,dite_eq_left hi] using Classical.choose_spec (available i hi)
  have injects : Set.InjOn pick (↑(Finset.range n) : Set Nat) := by
    intro i hI j hJ same
    have hi := Finset.mem_range.mp (show i ∈ Finset.range n from hI)
    have hj := Finset.mem_range.mp (show j ∈ Finset.range n from hJ)
    by_contra apart
    have p := (chosen i hi).2
    have q := (chosen j hj).2
    rw [same] at p
    have model := valid _ (chosen j hj).1
    exact (model _ (row_membership hi hj apart)).elim p q
  have sub : (Finset.range n).image pick ⊆ s.toFinset := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    exact List.mem_toFinset.mpr (chosen i (Finset.mem_range.mp hi)).1
  have sameCard := Finset.card_image_of_injOn injects
  have length := (Finset.card_le_card sub).trans (List.toFinset_card_le s)
  rw [sameCard,Finset.card_range] at length
  exact length

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation
