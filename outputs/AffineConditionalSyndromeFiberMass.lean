import AffineConditionalSyndromeRePairNative

/-! A dyadic union bound on the excluded choices in an affine fibre. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass

open Cslib Cslib.BitString
open scoped BigOperators

theorem avoid_mass {α ι : Type} [Fintype α] [Nonempty α] [Fintype ι]
    {Y : ι → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (read : ∀ i, α → Y i) (bad : ∀ i, Finset (Y i)) (sizes weight : ι → Nat) (total : Nat)
    (uniform : ∀ i (v : Y i), ((Finset.univ : Finset α).filter (fun x => read i x = v)).card =
      sizes i)
    (scaled : ∀ i, Fintype.card (Y i) * weight i = total)
    (room : ∑ i, (bad i).card * weight i < total) :
    ∃ x : α, ∀ i, read i x ∉ bad i := by
  classical
  let misses (i : ι) : Finset α := (Finset.univ : Finset α).filter fun x => read i x ∈ bad i
  have whole (i : ι) : Fintype.card α = Fintype.card (Y i) * sizes i := by
    have split := Finset.card_eq_sum_card_fiberwise (f := read i) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa only [uniform, Finset.card_univ, Finset.sum_const, smul_eq_mul] using split
  have counted (i : ι) : (misses i).card = (bad i).card * sizes i := by
    have split := Finset.card_eq_sum_card_fiberwise (s := misses i) (f := read i) (t := bad i)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [split]
    calc
      _ = ∑ v ∈ bad i, sizes i := by
        apply Finset.sum_congr rfl
        intro v hv
        have same : (misses i).filter (fun x => read i x = v) =
            (Finset.univ : Finset α).filter (fun x => read i x = v) := by
          ext x
          simp only [misses,Finset.mem_filter,Finset.mem_univ,true_and]
          exact ⟨fun h => h.2,fun h => ⟨h.symm ▸ hv,h⟩⟩
        rw [same,uniform]
      _ = _ := by simp only [Finset.sum_const,smul_eq_mul]
  by_contra none
  have cover : (Finset.univ : Finset α) ⊆ (Finset.univ : Finset ι).biUnion misses := by
    intro x _
    have fails : ∃ i, read i x ∈ bad i := by
      by_contra noBad
      exact none ⟨x,fun i hi => noBad ⟨i,hi⟩⟩
    obtain ⟨i,hi⟩ := fails
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have available : Fintype.card α ≤ ∑ i, (misses i).card := by
    rw [← Finset.card_univ]
    exact (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have piece (i : ι) : (misses i).card * total = Fintype.card α * ((bad i).card * weight i) := by
    rw [counted,whole i,← scaled i]
    ac_rfl
  have fits : Fintype.card α * total ≤ Fintype.card α * (∑ i, (bad i).card * weight i) := by
    calc
      _ ≤ (∑ i, (misses i).card) * total := Nat.mul_le_mul_right total available
      _ = _ := by simp only [Finset.sum_mul, piece, Finset.mul_sum]
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left room Fintype.card_pos)) fits

end BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass
