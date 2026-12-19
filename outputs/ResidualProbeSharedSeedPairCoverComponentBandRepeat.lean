import ResidualProbeSharedSeedPairCoverComponentBandProbeRound
import Mathlib.Data.Nat.Size
import Mathlib.Data.List.Forall2

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Repeated

open TwinQuotient (WeightedQuery weightedWithin)

def Refines (old next : Row) : Prop :=
  next.1 = old.1 ∧ old.2.1 ≤ next.2.1 ∧ next.2.2 ≤ old.2.2

theorem refines_self (r : Row) : Refines r r := ⟨rfl,le_rfl,le_rfl⟩

theorem refines_trans {a b c : Row} (ab : Refines a b) (bc : Refines b c) : Refines a c :=
  ⟨bc.1.trans ab.1,ab.2.1.trans bc.2.1,bc.2.2.trans ab.2.2⟩

theorem rows_refine_trans {a b c : List Row} (ab : List.Forall₂ Refines a b)
    (bc : List.Forall₂ Refines b c) : List.Forall₂ Refines a c := by
  induction ab generalizing c with
  | nil => cases bc; exact .nil
  | cons ab tail ih =>
    cases bc with
    | cons bc tails => exact .cons (refines_trans ab bc) (ih tails)

def potential (rows : List Row) : Nat := (rows.map fun r => (gap r.2).size).sum

theorem size_shrinks {a b : Nat} (pos : 0 < b) (small : a ≤ b/2) :
    a.size < b.size := by
  have divide : (b/2).bits = b.bits.tail := by rw [← Nat.div2_val,Nat.div2_bits_eq_tail]
  have len : 0 < b.bits.length := by rw [Nat.size_eq_bits_len]; exact Nat.size_pos.mpr pos
  have reduced : (b/2).size < b.size := by
    rw [← Nat.size_eq_bits_len (b/2),divide,List.length_tail,Nat.size_eq_bits_len]
    rw [Nat.size_eq_bits_len] at len
    omega
  exact (Nat.size_le_size small).trans_lt reduced

theorem row_improves {cap width b : Nat} {w : Edges} {rows : List Row} {r : Row}
    (here : r ∈ rows) (apart : rows.Pairwise Apart) (valid : ∀ s ∈ rows, Certified (s.1,w) s.2)
    (low : (totals rows).1 ≤ b) (high : b < (totals rows).2) :
    let next := (inspect cap width w b (totals rows) r).2
    Refines r next ∧ (next = r ∨ (gap next.2).size < (gap r.2).size) := by
  dsimp only
  by_cases openBand : r.2.1 < r.2.2
  · let others := otherBounds (totals rows) r
    let t := probeAt b r.2 others
    have showInspect : inspect cap width w b (totals rows) r =
        respond b others r t (ComponentBands.portfolio cap width ((r.1,w),t)) := by
      unfold inspect
      rw [ite_eq_left openBand]
    cases answer : ComponentBands.portfolio cap width ((r.1,w),t) with
    | none =>
      have unchanged : (inspect cap width w b (totals rows) r).2 = r := by
        rw [showInspect,answer]
        rfl
      rw [unchanged]
      exact ⟨refines_self r,.inl rfl⟩
    | some v =>
      have halfOr := inspect_resolves_or_halves here apart valid openBand low high answer
      have nextValid := inspect_certified (cap := cap) (width := width) (b := b)
        (total := totals rows) (valid r here)
      have ordered := nextValid.lower _ nextValid.upper
      have shrink {s : Row} (small : gap s.2 ≤ gap r.2/2) :
          (gap s.2).size < (gap r.2).size :=
        size_shrinks (by unfold gap; omega) small
      cases v
      · by_cases decisive : b ≤ t+others.1
        · have unchanged : (inspect cap width w b (totals rows) r).2 = r := by
            rw [showInspect,answer]
            simp only [respond,ite_eq_left decisive]
          rw [unchanged]
          exact ⟨refines_self r,.inl rfl⟩
        · have changed : inspect cap width w b (totals rows) r = (none,(r.1,(t+1,r.2.2))) := by
            rw [showInspect,answer]
            simp only [respond,ite_eq_right decisive]
          rw [changed] at halfOr ordered ⊢
          have half := halfOr.resolve_left (by simp)
          have lower : r.2.1 ≤ t+1 := by simp only [gap] at half; omega
          exact ⟨⟨rfl,lower,le_rfl⟩,.inr (shrink half)⟩
      · by_cases decisive : t+others.2 ≤ b
        · have unchanged : (inspect cap width w b (totals rows) r).2 = r := by
            rw [showInspect,answer]
            simp only [respond,ite_eq_left decisive]
          rw [unchanged]
          exact ⟨refines_self r,.inl rfl⟩
        · have changed : inspect cap width w b (totals rows) r = (none,(r.1,(r.2.1,t))) := by
            rw [showInspect,answer]
            simp only [respond,ite_eq_right decisive]
          rw [changed] at halfOr ordered ⊢
          have half := halfOr.resolve_left (by simp)
          have upper : t ≤ r.2.2 := by simp only [gap] at half; omega
          exact ⟨⟨rfl,le_rfl,upper⟩,.inr (shrink half)⟩
  · rw [inspect,ite_eq_right openBand]
    exact ⟨refines_self r,.inl rfl⟩

private theorem map_improves (rows : List Row) (f : Row → Row)
    (each : ∀ r ∈ rows, Refines r (f r) ∧ (f r = r ∨ (gap (f r).2).size < (gap r.2).size)) :
    List.Forall₂ Refines rows (rows.map f) ∧
      (rows.map f = rows ∨ potential (rows.map f) < potential rows) := by
  induction rows with
  | nil => exact ⟨.nil,.inl rfl⟩
  | cons r tail ih =>
    obtain ⟨head,improved⟩ := each r (List.mem_cons_self ..)
    obtain ⟨later,rest⟩ := ih (fun s hs => each s (List.mem_cons_of_mem _ hs))
    refine ⟨.cons head later,?_⟩
    rcases improved with unchanged | half <;> rcases rest with same | smaller
    · exact .inl (by simp only [List.map_cons,unchanged,same])
    · apply Or.inr
      simpa [potential,unchanged,Nat.add_lt_add_iff_left] using smaller
    · apply Or.inr
      simp only [potential,List.map_cons,List.sum_cons,same]
      exact Nat.add_lt_add_right half _
    · apply Or.inr
      simp only [potential,List.map_cons,List.sum_cons] at smaller ⊢
      omega

theorem offers_improve {cap width : Nat} {q : WeightedQuery} {rows : List Row}
    (apart : rows.Pairwise Apart) (valid : ∀ r ∈ rows, Certified (r.1,q.1.2) r.2) :
    let next := updated (offers cap width q rows)
    List.Forall₂ Refines rows next ∧ (next = rows ∨ potential next < potential rows) := by
  unfold offers
  dsimp only
  split
  · rename_i guard
    simpa only [updated,List.map_map,Function.comp_def] using
      map_improves rows (fun r => (inspect cap width q.1.2 q.2 (totals rows) r).2)
        (fun _ hr => row_improves hr apart valid guard.1 guard.2)
  · have eq : updated (rows.map fun r => (none,r)) = rows := by
      simp [updated,List.map_map,Function.comp_def]
    rw [eq]
    exact ⟨List.forall₂_same.mpr (fun r _ => refines_self r),.inl rfl⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Repeated
