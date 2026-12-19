import ResidualProbeSharedSeedPairCoverComponentBandFlanks

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Combined

open TwinQuotient (WeightedQuery weightedWithin)
open Repeated (Refines refines_self refines_trans)

def squareBits (d : Nat) : Nat := (d*d).size

def potential (rows : List Row) : Nat :=
  (rows.map fun row => squareBits (gap row.2)).sum

private theorem sq_lt_sq {a b : Nat} (h : a < b) : a*a < b*b :=
  (Nat.mul_le_mul_left a h.le).trans_lt (Nat.mul_lt_mul_of_pos_right h (by omega))

theorem square_bits_le (d : Nat) : squareBits d ≤ 2*d.size := by
  unfold squareBits
  apply Nat.size_le.mpr
  have h := sq_lt_sq (Nat.lt_size_self d)
  rw [← Nat.pow_add,← Nat.two_mul] at h
  exact h

theorem square_bits_strict {a b : Nat} (h : a.size < b.size) :
    squareBits a < squareBits b := by
  let k := b.size-1
  have low : 2^k ≤ b := Nat.lt_size.mp (by dsimp [k]; omega)
  have high : a < 2^k := Nat.size_le.mp (by dsimp [k]; omega)
  have small := sq_lt_sq high
  have large := Nat.mul_le_mul low low
  rw [← Nat.pow_add] at small large
  exact (Nat.size_le.mpr small).trans_lt (Nat.lt_size.mpr large)

theorem square_bits_contract {a b : Nat} (pos : 0 < b) (small : 3*a ≤ 2*b) :
    squareBits a < squareBits b := by
  have cross := Nat.mul_le_mul small small
  have left : (3*a)*(3*a) = 9*(a*a) := by ring
  have right : (2*b)*(2*b) = 4*(b*b) := by ring
  rw [left,right] at cross
  have half : a*a ≤ (b*b)/2 := by omega
  exact Repeated.size_shrinks (Nat.mul_pos pos pos) half

private theorem rows_improve (rows : List Row) (f : Row → Row)
    (each : ∀ r ∈ rows, Refines r (f r) ∧ (f r = r ∨ squareBits (gap (f r).2) < squareBits (gap r.2))) :
    List.Forall₂ Refines rows (rows.map f) ∧
      (rows.map f = rows ∨ potential (rows.map f) < potential rows) := by
  induction rows with
  | nil => exact ⟨.nil,.inl rfl⟩
  | cons r tail ih =>
    obtain ⟨head,changed⟩ := each r (List.mem_cons_self ..)
    obtain ⟨after,rest⟩ := ih (fun s hs => each s (List.mem_cons_of_mem _ hs))
    refine ⟨.cons head after,?_⟩
    rcases changed with sameHead | smallerHead <;> rcases rest with same | smaller
    · exact .inl (by simp only [List.map_cons,sameHead,same])
    · apply Or.inr
      simpa [potential,sameHead,Nat.add_lt_add_iff_left] using smaller
    · apply Or.inr
      simp only [potential,List.map_cons,List.sum_cons,same]
      exact Nat.add_lt_add_right smallerHead _
    · apply Or.inr
      simp only [potential,List.map_cons,List.sum_cons] at smaller ⊢
      omega

theorem central_improves {cap width : Nat} {q : WeightedQuery} {rows : List Row}
    (apart : rows.Pairwise Apart) (valid : ∀ r ∈ rows, Certified (r.1,q.1.2) r.2) :
    let next := updated (SharedProbe.offers cap width q rows)
    List.Forall₂ Refines rows next ∧ (next = rows ∨ potential next < potential rows) := by
  unfold SharedProbe.offers
  dsimp only
  split
  · rename_i inside
    simpa only [updated,List.map_map,Function.comp_def] using
      rows_improve rows (fun r => (SharedProbe.inspect cap width q.1.2 q.2 (totals rows) r).2)
        (fun r present => by
          obtain ⟨refined,equal | smaller⟩ := Repeated.row_improves (cap := cap) (width := width)
            present apart valid inside.1 inside.2
          · exact ⟨refined,.inl equal⟩
          · exact ⟨refined,.inr (square_bits_strict smaller)⟩)
  · have eq : updated (rows.map fun r => (none,r)) = rows := by
      simp [updated,List.map_map,Function.comp_def]
    rw [eq]
    exact ⟨List.forall₂_same.mpr (fun r _ => refines_self r),.inl rfl⟩

private theorem reply_refines {b t : Nat} {rest : Band} {r : Row} {v : Bool}
    (lo : r.2.1 ≤ t) (hi : t < r.2.2) : Refines r (respond b rest r t (some v)).2 := by
  cases v
  · by_cases dec : b ≤ t+rest.1
    · simpa [respond,dec] using refines_self r
    · simp only [respond,ite_eq_right dec]
      exact ⟨rfl,Nat.le_succ_of_le lo,le_rfl⟩
  · by_cases dec : t+rest.2 ≤ b
    · simpa [respond,dec] using refines_self r
    · simp only [respond,ite_eq_right dec]
      exact ⟨rfl,le_rfl,hi.le⟩

private theorem decisive_keeps {b t : Nat} {rest : Band} {r : Row} {v a : Bool}
    (decided : (respond b rest r t (some v)).1 = some a) :
    (respond b rest r t (some v)).2 = r := by
  cases v
  · by_cases dec : b ≤ t+rest.1
    · simp [respond,dec]
    · simp [respond,dec] at decided
  · by_cases dec : t+rest.2 ≤ b
    · simp [respond,dec]
    · simp [respond,dec] at decided

theorem flank_row_improves (oracle : Flanks.Oracle) (w : Edges) (b : Nat) (total : Band) (r : Row) :
    let next := (Flanks.inspect oracle w b total r).2
    Refines r next ∧ (next = r ∨ squareBits (gap next.2) < squareBits (gap r.2)) := by
  unfold Flanks.inspect
  dsimp only
  split
  · rename_i opened
    split
    · rename_i t v checked
      have positions := Flanks.positions_inside opened
      have limits := (Flanks.pick_reply checked).1
      have low : (Flanks.positions r.2).1 ≤ t :=
        limits.elim le_of_eq (fun h => h ▸ positions.2.1)
      have high : t ≤ (Flanks.positions r.2).2 :=
        limits.elim (fun h => h ▸ positions.2.1) (fun h => h.ge)
      refine ⟨reply_refines (positions.1.trans low) (high.trans_lt positions.2.2),?_⟩
      cases voted : (respond b (otherBounds total r) r t (some v)).1 with
      | some answer => exact .inl (decisive_keeps voted)
      | none =>
        have contraction := Flanks.respond_contracts opened low high voted
        exact .inr (square_bits_contract (by unfold gap; omega) contraction)
    · exact ⟨refines_self r,.inl rfl⟩
  · exact ⟨refines_self r,.inl rfl⟩

theorem flank_improves (oracle : Flanks.Oracle) (q : WeightedQuery) (rows : List Row) :
    let next := updated (Flanks.offers oracle q rows)
    List.Forall₂ Refines rows next ∧ (next = rows ∨ potential next < potential rows) := by
  simpa only [Flanks.offers,updated,List.map_map,Function.comp_def] using
    rows_improve rows (fun r => (Flanks.inspect oracle q.1.2 q.2 (totals rows) r).2)
      (fun r _ => flank_row_improves oracle q.1.2 q.2 (totals rows) r)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Combined
