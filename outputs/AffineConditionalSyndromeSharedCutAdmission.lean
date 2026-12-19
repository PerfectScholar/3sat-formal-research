import AffineConditionalSyndromeSharedCutProposal

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut

open Cslib Cslib.BitString

set_option maxHeartbeats 1100000

def overlap (q : Cut) : Nat :=
  rank q.2.1.flatten + rank q.2.2.flatten - rank (q.2.1 ++ q.2.2).flatten

theorem overlap_exact {q : Cut} (wide : Width q) :
    overlap q = cutRank (span q.1.length q.2.1.flatten) (span q.1.length q.2.2.flatten) := by
  let m := q.1.length
  let ls := q.2.1.flatten
  let rs := q.2.2.flatten
  let L := span m ls
  let R := span m rs
  have wx : ∀ x ∈ ls ++ rs,x.length = m := by
    simpa only [Width,List.flatten_append] using wide
  have span_append : span m (ls ++ rs) = L ⊔ R := by
    apply le_antisymm
    · apply FiberMass.generators_le
      intro x hx
      exact (List.mem_append.mp hx).elim (fun h => Submodule.mem_sup_left (own_span m h))
        (fun h => Submodule.mem_sup_right (own_span m h))
    · exact sup_le (span_mono _ (fun _ h => List.mem_append_left _ h))
        (span_mono _ (fun _ h => List.mem_append_right _ h))
  change rank ls + rank rs - rank (q.2.1 ++ q.2.2).flatten = cutRank L R
  rw [List.flatten_append,rank_is_dimension (fun _ h => wx _ (List.mem_append_left _ h)),
    rank_is_dimension (fun _ h => wx _ (List.mem_append_right _ h)),rank_is_dimension wx,
    span_append,cutRank,finrank_submoduleZModIso]
  rw [← finrank_sup_add_finrank_inf_bool L R]
  exact Nat.add_sub_cancel_left ..

/-- Check compatible span and shared dimension before building or running interface branches. -/
def attemptRankFirst (k : Nat) (q : Cut) : Option Bool :=
  let norm := normalize q
  if inSpan (norm.2.1 ++ norm.2.2).flatten norm.1 then
    if overlap norm ≤ k then
      let hint := propose norm
      anyReply ((enumerate norm.1.length k hint.2).map (answer norm hint))
    else none
  else some false

theorem attemptRankFirst_eq (k : Nat) (q : Cut) : attemptRankFirst k q = attempt k q := by
  let norm := normalize q
  change (if inSpan (norm.2.1 ++ norm.2.2).flatten norm.1 then _ else some false) =
    (if inSpan (norm.2.1 ++ norm.2.2).flatten norm.1 then _ else some false)
  split
  · rename_i compatible
    obtain ⟨good,count⟩ := propose_valid_and_count (normalize_width q) compatible
    have size : (propose (normalize q)).2.length = overlap (normalize q) :=
      count.trans (overlap_exact (normalize_width q)).symm
    unfold withInterface
    simp only [good,size,Bool.and_true,decide_eq_true_eq]
  · rfl

theorem attemptRankFirst_sound {k : Nat} {q : Cut} {v : Bool}
    (found : attemptRankFirst k q = some v) : v = true ↔ HasSum q :=
  attempt_sound ((attemptRankFirst_eq k q) ▸ found)

theorem compatible_above_cap {k : Nat} {q : Cut}
    (compatible : inSpan ((normalize q).2.1 ++ (normalize q).2.2).flatten (normalize q).1 = true)
    (large : k < overlap (normalize q)) : attempt k q = none := by
  rw [← attemptRankFirst_eq]
  unfold attemptRankFirst
  rw [ite_eq_left compatible,ite_eq_right (Nat.not_le_of_gt large)]

theorem compatible_within_cap {k : Nat} {q : Cut}
    (compatible : inSpan ((normalize q).2.1 ++ (normalize q).2.2).flatten (normalize q).1 = true)
    (small : overlap (normalize q) ≤ k) :
    let norm := normalize q
    let hint := propose norm
    attempt k q = anyReply ((enumerate norm.1.length k hint.2).map (answer norm hint)) := by
  rw [← attemptRankFirst_eq]
  unfold attemptRankFirst
  rw [ite_eq_left compatible,ite_eq_left small]

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut

