import ResidualProbeSharedSeedPairCoverComponentBandBankPeelNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition

open Leaves.Closure.Joint.Neighborhood

theorem accepted_profile {g : Edges} {side : List Nat} {p : PeelPacket}
    (ok : Crown.accept g side = some p) :
    let cross := Crown.incident g side
    let head := Crown.head cross side
    head ≠ [] ∧ head.length ≤ side.length ∧ Crown.independent g side = true ∧
      pairMinimum cross = some head.length ∧ p = (Pivot.drop g head,head.length) := by
  unfold Crown.accept at ok
  dsimp only [Crown.profile] at ok
  split at ok
  · simp at ok
  rename_i gate
  have ready : (Crown.head (Crown.incident g side) side).isEmpty = false ∧
      (Crown.head (Crown.incident g side) side).length ≤ side.length ∧ Crown.independent g side = true := by
    simp only [Bool.or_eq_true,not_or,decide_eq_true_eq,Bool.not_eq_true',Nat.not_lt] at gate
    exact ⟨Bool.eq_false_iff.mpr gate.1.1,gate.1.2,by
      cases h : Crown.independent g side <;> simp [h] at gate ⊢⟩
  split at ok
  · rename_i matched
    refine ⟨fun h => ?_,ready.2.1,ready.2.2,beq_iff_eq.mp matched,(Option.some.inj ok).symm⟩
    simp [h] at ready
  · simp at ok

theorem accepted_tight {g : Edges} {side : List Nat} {p : PeelPacket}
    (active : side ⊆ vertices g) (unique : side.Nodup) (ok : Crown.accept g side = some p) :
    DoubleCover.Tie.Tight g side.toFinset (Crown.head (Crown.incident g side) side).toFinset := by
  let cross := Crown.incident g side
  let head := Crown.head cross side
  obtain ⟨nonempty,room,independent,_,_⟩ := accepted_profile ok
  have headUnique : head.Nodup := (List.nodup_dedup _).filter _
  have sideLive : side.toFinset.Nonempty := by
    apply Finset.card_pos.mp
    have positive : 0 < head.length := List.length_pos_iff.mpr nonempty
    rw [List.toFinset_card_of_nodup unique]
    exact positive.trans_le room
  have subCross : cross ⊆ g := fun _ h => (Crown.incident_iff.mp h).1
  refine ⟨sideLive,fun _ h => List.mem_toFinset.mpr (active (List.mem_toFinset.mp h)),
    fun _ h => List.mem_toFinset.mpr (Pivot.vertices_mono subCross (Crown.head_iff.mp (List.mem_toFinset.mp h)).1),
    Finset.disjoint_left.mpr (fun _ h j => (Crown.head_iff.mp (List.mem_toFinset.mp j)).2 (List.mem_toFinset.mp h)),?_,?_⟩
  · intro e present
    have safe := Crown.independent_exact.mp independent e present
    constructor
    · intro h
      have used := List.mem_toFinset.mp h
      have crossed : e ∈ cross := Crown.incident_iff.mpr ⟨present,.inl used⟩
      exact List.mem_toFinset.mpr (Crown.head_iff.mpr
        ⟨vertices_iff.mpr ⟨e,crossed,.inr rfl⟩,fun other => safe ⟨used,other⟩⟩)
    · intro h
      have used := List.mem_toFinset.mp h
      have crossed : e ∈ cross := Crown.incident_iff.mpr ⟨present,.inr used⟩
      exact List.mem_toFinset.mpr (Crown.head_iff.mpr
        ⟨vertices_iff.mpr ⟨e,crossed,.inl rfl⟩,fun other => safe ⟨other,used⟩⟩)
  · rw [List.toFinset_card_of_nodup headUnique,List.toFinset_card_of_nodup unique]
    exact room

theorem pair_requires_global_pin {g : Edges} {a b : Nat} {p : PeelPacket}
    (ok : tryPair g a b = some p) : (DoubleCover.Tie.pick g).isSome := by
  have names : candidate g a b ⊆ vertices g := fun _ h => (List.mem_filter.mp h).1
  have unique : (candidate g a b).Nodup := (List.nodup_dedup _).filter _
  have tight := accepted_tight names unique ok
  cases outcome : DoubleCover.Tie.pick g with
  | none => exact ((DoubleCover.Tie.pick_none_tight g).mp outcome ⟨_,_,tight⟩).elim
  | some v => rfl

theorem no_pair_after_global_stall {g : Edges} (stopped : DoubleCover.Tie.pick g = none) :
    discover g = none := by
  cases h : discover g with
  | none => rfl
  | some p =>
    obtain ⟨_,a,_,_,first,_⟩ := List.findSome?_eq_some_iff.mp h
    obtain ⟨_,b,_,_,pair,_⟩ := List.findSome?_eq_some_iff.mp first
    have has := pair_requires_global_pin pair
    simp [stopped] at has

theorem no_pair_after_global_closure (g : Edges) : discover (DoubleCover.Tie.close g).1 = none :=
  no_pair_after_global_stall (DoubleCover.Tie.close_stops g)

theorem bank_detected_by_global_rule (cap width : Nat) (q : FixedPadding.Query) :
    (DoubleCover.Tie.pick (hardQuery cap width q).1.1).isSome := by
  let m := scale cap width
  have pos : 0 < m := by unfold m scale; omega
  exact pair_requires_global_pin (checked_peel (g := q.1) (a := 0) (b := m) pos (Nat.le_refl m) (by omega))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition
