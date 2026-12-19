import ResidualConditionalPartitionTransversalMatchingComplete

/-! The number of unmatched left blocks equals the largest deficiency
over left block subsets. This gives a sharp obstruction to shared free
coordinates even when the two charts have equal numbers of blocks. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal

open Cslib.Algorithms.Lean.MaxFlow (IsMatching matchedLeft matchedRight mem_matchedLeft mem_matchedRight
  card_matchedLeft card_matchedRight exists_maxMatching_eq_minVertexCover VertexCover
  hasPerfectMatching_iff_exists_matching_card)

set_option maxRecDepth 9000
set_option maxHeartbeats 2200000

noncomputable def neighbors (s : Switch) (left : Finset (Fin (blockCount s))) :
    Finset (Fin (blockCount s)) := by
  classical
  exact Finset.univ.filter (fun v => ∃ u ∈ left,blockGraph s (u,v) = true)

theorem mem_neighbors {s : Switch} {left : Finset (Fin (blockCount s))} {v : Fin (blockCount s)} :
    v ∈ neighbors s left ↔ ∃ u ∈ left,blockGraph s (u,v) = true := by
  classical
  simp [neighbors]

theorem deficiency_le_unmatched (s : Switch) (left : Finset (Fin (blockCount s))) :
    left.card - (neighbors s left).card ≤ blockCount s - (selectedMatching s).card := by
  classical
  let M := selectedMatching s
  let inside := M.filter (fun e => e.1 ∈ left)
  have matchM := (selected_maximum s).1
  have entered : inside ⊆ M := Finset.filter_subset _ _
  have matchInside : IsMatching (blockGraph s) inside :=
    ⟨fun e used => matchM.1 e (entered used),
      fun u v w first second => matchM.2.1 u v w (entered first) (entered second),
      fun u v w first second => matchM.2.2 u v w (entered first) (entered second)⟩
  have allLeft : matchedLeft inside = left ∩ matchedLeft M := by
    ext u
    simp only [mem_matchedLeft,Finset.mem_inter,inside,Finset.mem_filter]
    constructor
    · rintro ⟨v,edge,used⟩
      exact ⟨used,v,edge⟩
    · rintro ⟨used,v,edge⟩
      exact ⟨v,edge,used⟩
  have rightNeighbors : matchedRight inside ⊆ neighbors s left := by
    intro v used
    obtain ⟨u,edge⟩ := mem_matchedRight.mp used
    obtain ⟨inM,ul⟩ := Finset.mem_filter.mp edge
    exact mem_neighbors.mpr ⟨u,ul,matchM.1 (u,v) inM⟩
  have covered := Finset.card_le_card rightNeighbors
  rw [card_matchedRight matchInside,← card_matchedLeft matchInside,allLeft] at covered
  have unselected : left \ matchedLeft M ⊆ Finset.univ \ matchedLeft M :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ left) (fun _ used => used)
  have count := Finset.card_le_card unselected
  rw [Finset.card_sdiff,Finset.card_sdiff_of_subset (Finset.subset_univ (matchedLeft M)),
    Finset.card_univ,Fintype.card_fin,card_matchedLeft matchM,Finset.inter_comm] at count
  omega

theorem deficiency_attains_unmatched (s : Switch) :
    ∃ left : Finset (Fin (blockCount s)),
      left.card - (neighbors s left).card = blockCount s - (selectedMatching s).card := by
  classical
  obtain ⟨M,cover,maximal,covers,equal⟩ := exists_maxMatching_eq_minVertexCover (blockGraph s)
  have sameCard : M.card = (selectedMatching s).card :=
    Nat.le_antisymm ((selected_maximum s).2 M maximal.1) (maximal.2 _ (selected_maximum s).1)
  let left := Finset.univ \ cover.left
  have small : neighbors s left ⊆ cover.right := by
    intro v hv
    obtain ⟨u,used,edge⟩ := mem_neighbors.mp hv
    exact (covers.1 u v edge).resolve_left (Finset.mem_sdiff.mp used).2
  have hSize : left.card + cover.left.card = blockCount s := by
    unfold left
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ cover.left),Finset.card_univ,Fintype.card_fin]
  have coverSize : cover.left.card + cover.right.card = (selectedMatching s).card :=
    equal.symm.trans sameCard
  have upper := deficiency_le_unmatched s left
  have right := Finset.card_le_card small
  exact ⟨left,le_antisymm upper (by omega)⟩

theorem discover_none_iff_deficiency (s : Switch) :
    discover s = none ↔ (axis s true).length ≠ blockCount s ∨
      ∃ left : Finset (Fin (blockCount s)), (neighbors s left).card < left.card := by
  constructor
  · intro absent
    by_cases same : (axis s true).length = blockCount s
    · apply Or.inr
      have atMost := (selected_maximum s).1.card_le_card_left.trans_eq (Fintype.card_fin _)
      have short : (selectedMatching s).card < blockCount s := by
        by_contra! full
        have perfect := (hasPerfectMatching_iff_exists_matching_card (blockGraph s)).mpr
          ⟨selectedMatching s,(selected_maximum s).1,
            (Nat.le_antisymm atMost full).trans (Fintype.card_fin _).symm⟩
        have existsValid := (valid_iff_perfect_incidence s).mpr ⟨same,perfect⟩
        have found := (discover_complete s).mpr existsValid
        rw [absent] at found
        cases found
      obtain ⟨left,attained⟩ := deficiency_attains_unmatched s
      exact ⟨left,by omega⟩
    · exact Or.inl same
  · intro obstruction
    cases found : discover s with
    | none => rfl
    | some ks =>
      have valid := discover_sound found
      rcases obstruction with unequal | ⟨left,short⟩
      · exact (unequal (balanced_axis_sizes valid)).elim
      · obtain ⟨M,matchM,size⟩ := reference_matching valid
        have full := (selected_maximum s).2 M matchM
        rw [size] at full
        have bound := deficiency_le_unmatched s left
        omega

theorem bottleneck_unmatched : blockCount bottleneck - (selectedMatching bottleneck).card = 1 := by
  decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Transversal
