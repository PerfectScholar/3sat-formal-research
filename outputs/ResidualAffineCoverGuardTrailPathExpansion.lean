import ResidualAffineCoverGuardTrailPathCut

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.Path

open Cslib.Logic.PL Cslib.Complexity
open DistinctSupports (support support_triple)
open Linear (query)

set_option maxRecDepth 12200
set_option maxHeartbeats 2700000

private def rightName (t i : Nat) : Nat := if i ≤ t then link i else pad (t+3)

private def leftName (t i : Nat) : Nat := if i = 0 then pad (t+2) else link (i-1)

private theorem source_names {t i : Nat} (valid : i < t+2) :
    pad i ∈ support (rowAt t i) ∧ leftName t i ∈ support (rowAt t i) ∧
      rightName t i ∈ support (rowAt t i) := by
  by_cases first : i = 0
  · subst i
    simp [rowAt,leftName,rightName,support_triple]
  · by_cases middle : i ≤ t
    · simp [rowAt,leftName,rightName,support_triple,first,middle]
    · have atEnd : i = t+1 := by omega
      subst i
      simp [rowAt,leftName,rightName,support_triple,middle]

private theorem mem_footprint {f : CNF Nat} {v : Nat} :
    v ∈ footprint f ↔ ∃ c ∈ f, v ∈ support c := by
  induction f with
  | nil => simp [footprint]
  | cons c f ih =>
    change v ∈ support c ∪ footprint f ↔ _
    rw [Finset.mem_union,ih]
    constructor
    · rintro (here | ⟨d,hd,there⟩)
      · exact ⟨c,by simp,here⟩
      · exact ⟨d,by simp [hd],there⟩
    · rintro ⟨d,dused,there⟩
      rcases List.mem_cons.mp dused with rfl | tail
      · exact Or.inl there
      · exact Or.inr ⟨d,tail,there⟩

theorem chain_expansion (t k : Nat) : ExpansionThrough (chain t) k := by
  classical
  intro xs included distinct nonempty _
  let positions := (Finset.range (t+2)).filter fun i => rowAt t i ∈ xs
  have tracked (i : Nat) : i ∈ positions ↔ i < t+2 ∧ rowAt t i ∈ xs := by
    simp [positions]
  have imageEq : positions.image (rowAt t) = xs.toFinset := by
    ext r
    constructor
    · intro seen
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp seen
      exact List.mem_toFinset.mpr ((tracked i).mp hi).2
    · intro seen
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (included (List.mem_toFinset.mp seen))
      exact Finset.mem_image.mpr ⟨i,(tracked i).mpr ⟨List.mem_range.mp hi,List.mem_toFinset.mp seen⟩,rfl⟩
  have disambiguate : Set.InjOn (rowAt t) (↑positions : Set Nat) := by
    intro i hi j hj same
    exact row_inj_on ((tracked i).mp hi).1 ((tracked j).mp hj).1 same
  have card : positions.card = xs.length := by
    have count := Finset.card_image_iff.mpr disambiguate
    rw [imageEq,List.toFinset_card_of_nodup distinct] at count
    exact count.symm
  let before := positions.image pad
  let after := positions.image (rightName t)
  have beforeCard : before.card = xs.length := by
    have inj : Function.Injective pad := fun _ _ same => by dsimp [pad] at same; omega
    exact (Finset.card_image_of_injective positions inj).trans card
  have afterCard : after.card = xs.length := by
    have inj : Set.InjOn (rightName t) (↑positions : Set Nat) := by
      intro i hi j hj same
      have iRange := ((tracked i).mp hi).1
      have jRange := ((tracked j).mp hj).1
      by_cases beforeI : i ≤ t <;> by_cases beforeJ : j ≤ t <;>
        simp [rightName,beforeI,beforeJ,pad,link] at same <;> omega
    exact (Finset.card_image_iff.mpr inj).trans card
  have separate : Disjoint before after := Finset.disjoint_left.mpr (by
    intro v hasPad hasLink
    obtain ⟨i,hi,pin⟩ := Finset.mem_image.mp hasPad
    obtain ⟨j,hj,right⟩ := Finset.mem_image.mp hasLink
    have info := ((tracked i).mp hi).1
    have same := pin.trans right.symm
    by_cases phase : j ≤ t <;> simp [rightName,phase,pad,link] at same <;> omega)
  have any : positions.Nonempty := Finset.card_pos.mp (by omega)
  let first := positions.min' any
  have firstIn : first ∈ positions := Finset.min'_mem positions any
  let extra := leftName t first
  have absent : extra ∉ before ∪ after := by
    intro shares
    rcases Finset.mem_union.mp shares with hp | hq
    · obtain ⟨i,hi,same⟩ := Finset.mem_image.mp hp
      have iRange := ((tracked i).mp hi).1
      by_cases atStart : first = 0 <;>
        simp [extra,leftName,atStart,pad,link] at same <;> omega
    · obtain ⟨i,hi,same⟩ := Finset.mem_image.mp hq
      have near : first ≤ i := Finset.min'_le positions i hi
      by_cases atStart : first = 0 <;> by_cases phase : i ≤ t <;>
        simp [extra,leftName,rightName,atStart,phase,pad,link] at same <;> omega
  have scope : insert extra (before ∪ after) ⊆ footprint xs := by
    intro v used
    apply mem_footprint.mpr
    rcases Finset.mem_insert.mp used with rfl | rest
    · have info := (tracked first).mp firstIn
      exact ⟨rowAt t first,info.2,(source_names info.1).2.1⟩
    · rcases Finset.mem_union.mp rest with hp | hq
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
        have info := (tracked i).mp hi
        exact ⟨rowAt t i,info.2,(source_names info.1).1⟩
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
        have info := (tracked i).mp hi
        exact ⟨rowAt t i,info.2,(source_names info.1).2.2⟩
  have lower := Finset.card_le_card scope
  rw [Finset.card_insert_of_notMem absent,Finset.card_union_of_disjoint separate,beforeCard,afterCard] at lower
  omega

theorem path_achieves_bound (t : Nat) :
    ExpansionThrough (chain t) (t+4) ∧
      rank [] (seed t) = t+4 ∧
      impossible (query (chain t)) (seed t) = true ∧
      (∃ trace,RefutationTrace (chain t) (seed t) trace) ∧
      ∀ trace,RefutationTrace (chain t) (seed t) trace → trace.length = t+2 := by
  exact ⟨chain_expansion t _,seed_rank t,chain_refuted t,
    rank_refutation_trace (chain_shape t) (chain_nonzero t) (seed_live t) (chain_refuted t),
    fun _ found => refutation_length_exact found⟩

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.Path
