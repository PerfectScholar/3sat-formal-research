import ResidualLinearSevenSigns

namespace CanonicalResidual.LinearTwoPinMinimum.SevenDiagrams

open Finset

private def pairsFor (t : Nat) : List Nat :=
  (List.range 32).filter fun m => (width m == 2) && decide (width (m &&& t) ≤ 1)

private def shapes (t : Nat) : List (List Nat) :=
  ((pairsFor t).sublistsLen 5).map (List.cons t)

private def checked (t : Nat) : Bool := (shapes t).all checks

set_option maxRecDepth 140000 in
set_option maxHeartbeats 52000000 in
private theorem verified {t : Nat} (small : t < 32) (three : width t = 3) :
    checked t = true := by
  have cert : (List.range 32).all (fun r => (width r != 3) || checked r) = true := by decide +kernel
  have hit := List.all_eq_true.mp cert t (List.mem_range.mpr small)
  simpa [three] using hit

theorem one_wide_five_names_live {s : Finset Nat} (six : s.card = 6)
    (proper : ∀ r ∈ s, r < 32 ∧ (width r = 2 ∨ width r = 3))
    (pairing : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → width (r &&& t) ≤ 1)
    (one : (s.filter fun r => width r = 3).card = 1) : SignedLive s.toList := by
  obtain ⟨t,only⟩ := Finset.card_eq_one.mp one
  have w : t ∈ s.filter (fun r => width r = 3) := by simp [only]
  obtain ⟨used,three⟩ := Finset.mem_filter.mp w
  have rest (r : Nat) (hr : r ∈ s) (different : r ≠ t) : width r = 2 := by
    rcases (proper r hr).2 with two | wide
    · exact two
    · exact False.elim (different (Finset.mem_singleton.mp (only ▸ Finset.mem_filter.mpr ⟨hr,wide⟩)))
  have pairs_mem {r : Nat} : r ∈ pairsFor t ↔ r < 32 ∧ width r = 2 ∧ width (r &&& t) ≤ 1 := by
    simp [pairsFor,Bool.and_eq_true]
  let short := (pairsFor t).filter fun r => decide (r ∈ s.erase t)
  have same : short.toFinset = s.erase t := by
    ext r
    rw [List.mem_toFinset,List.mem_filter]
    constructor
    · exact fun h => of_decide_eq_true h.2
    · intro hr
      obtain ⟨diff,inS⟩ := Finset.mem_erase.mp hr
      exact ⟨pairs_mem.mpr ⟨(proper r inS).1,rest r inS diff,pairing r inS t used diff⟩,decide_eq_true hr⟩
  have ordered : short.Nodup := ((List.nodup_range).filter _).filter _
  have count : short.length = 5 := by
    rw [← List.toFinset_card_of_nodup ordered,same,Finset.card_erase_of_mem used,six]
  have present : t :: short ∈ shapes t := List.mem_map.mpr
    ⟨short,List.mem_sublistsLen.mpr ⟨List.filter_sublist,count⟩,rfl⟩
  have signed := signed_from_check (List.all_eq_true.mp (verified (proper t used).1 three) _ present)
  intro signs
  obtain ⟨a,model⟩ := signed signs
  refine ⟨a,fun r hr => model r ?_⟩
  have inS := Finset.mem_toList.mp hr
  by_cases eq : r = t
  · exact List.mem_cons.mpr (.inl eq)
  · exact List.mem_cons.mpr (.inr (List.mem_toFinset.mp (same.symm ▸ Finset.mem_erase.mpr ⟨eq,inS⟩)))

end CanonicalResidual.LinearTwoPinMinimum.SevenDiagrams
