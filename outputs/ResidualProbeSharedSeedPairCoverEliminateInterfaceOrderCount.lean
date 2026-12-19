import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrder

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface

open Function

theorem candidates_nodup {names : List Nat} (distinct : names.Nodup) (k : Nat) :
    (candidates k names).Nodup := by
  induction k with
  | zero => simp [candidates]
  | succ k ih =>
    rw [candidates,List.nodup_flatMap]
    refine ⟨?_,ih.imp ?_⟩
    · intro tail _
      exact (distinct.filter _).map (fun _ _ h => List.cons.inj h |>.1)
    · intro a b ne row ha hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,eq⟩ := List.mem_map.mp hb
      exact ne (List.cons.inj eq).2.symm

theorem candidates_length {names : List Nat} (distinct : names.Nodup) (k : Nat) :
    (candidates k names).length = names.length.choose k := by
  let ordered := names.toFinset.sort (· ≤ ·)
  have orderedLE : ordered.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have distinctOrder : ordered.Nodup := Finset.sort_nodup _ _
  have orderedLT : ordered.Pairwise (· < ·) :=
    orderedLE.imp₂ (fun _ _ le ne => Nat.lt_of_le_of_ne le ne) distinctOrder
  have atName (x : Nat) : x ∈ ordered ↔ x ∈ names := by simp [ordered]
  have equalMembers (row : List Nat) : row ∈ candidates k names ↔ row ∈ ordered.sublistsLen k := by
    rw [candidates_spec,List.mem_sublistsLen]
    constructor
    · rintro ⟨size,inside,sorted⟩
      have sub : row ⊆ ordered := fun x hx => (atName x).mpr (inside hx)
      have same := List.subperm_of_subset sorted.nodup sub
      exact ⟨List.sublist_of_subperm_of_pairwise same (sorted.imp Nat.le_of_lt) orderedLE,size⟩
    · rintro ⟨part,size⟩
      exact ⟨size,fun x hx => (atName x).mp (part.subset hx),orderedLT.sublist part⟩
  have perm := (List.perm_ext_iff_of_nodup (candidates_nodup distinct k)
    (List.nodup_sublistsLen k orderedLT.nodup)).mpr equalMembers
  rw [perm.length_eq,List.length_sublistsLen,Finset.length_sort,List.toFinset_card_of_nodup distinct]

private theorem central_lower (k : Nat) : 2^k ≤ (2*k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have oneLarger : (2*k).choose k ≤ (2*k+1).choose k := Nat.choose_le_choose k (by omega)
    have equal : (2*k+1).choose (k+1) = (2*k+1).choose k := by
      have same : 2*k+1-(k+1) = k := by omega
      simpa only [same] using (Nat.choose_symm (show k+1 ≤ 2*k+1 by omega)).symm
    rw [show 2*(k+1) = (2*k+1)+1 by omega,Nat.choose_succ_succ,pow_succ,equal]
    have bound := ih.trans oneLarger
    omega

theorem growing_interface_count (k : Nat) :
    2^k ≤ (candidates k (List.range (2*k))).length := by
  rw [candidates_length List.nodup_range k,List.length_range]
  exact central_lower k

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface
