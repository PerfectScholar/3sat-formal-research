import AffineConditionalSyndromeFiberLinear

/-! Charge two overlapping bad events once, using their joint fibre cardinality. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass

open scoped BigOperators

theorem scaled_preimage {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (blocked : Finset B) (cap scale D : Nat)
    (uniform : ∀ y, ((Finset.univ : Finset A).filter (fun x => f x = y)).card = cap)
    (denom : Fintype.card B * scale = D) :
    ((Finset.univ : Finset A).filter (fun x => f x ∈ blocked)).card * D =
      Fintype.card A * (blocked.card * scale) := by
  classical
  let misses := (Finset.univ : Finset A).filter fun x => f x ∈ blocked
  have whole : Fintype.card A = Fintype.card B * cap := by
    have split := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa only [uniform,Finset.card_univ,Finset.sum_const,smul_eq_mul] using split
  have piece : misses.card = blocked.card * cap := by
    have split := Finset.card_eq_sum_card_fiberwise (s := misses) (f := f) (t := blocked)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [split]
    calc
      _ = ∑ y ∈ blocked, cap := by
        apply Finset.sum_congr rfl
        intro y hy
        have eq : misses.filter (fun x => f x = y) =
            (Finset.univ : Finset A).filter (fun x => f x = y) := by
          ext x
          simp only [misses,Finset.mem_filter,Finset.mem_univ,true_and]
          exact ⟨And.right,fun h => ⟨h.symm ▸ hy,h⟩⟩
        rw [eq,uniform]
      _ = _ := by simp only [Finset.sum_const,smul_eq_mul]
  change misses.card * D = _
  rw [piece,whole,← denom]
  ac_rfl

private theorem cover_overlap {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq A]
    (miss : ι → Finset A) (i j : ι) (distinct : i ≠ j)
    (covered : ∀ x : A, ∃ k, x ∈ miss k) :
    Fintype.card A + (miss i ∩ miss j).card ≤ ∑ k, (miss k).card := by
  classical
  let other := ((Finset.univ : Finset ι).erase i).erase j
  have within : (Finset.univ : Finset A) ⊆ (miss i ∪ miss j) ∪ other.biUnion miss := by
    intro x _
    obtain ⟨k,hk⟩ := covered x
    by_cases eqi : k = i
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (eqi ▸ hk))))
    by_cases eqj : k = j
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (eqj ▸ hk))))
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨k,by simp [other,eqi,eqj],hk⟩))
  have hUnion := (Finset.card_le_card within).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hTwo := Finset.card_union_add_card_inter (miss i) (miss j)
  have hx := Finset.add_sum_erase (Finset.univ : Finset ι) (fun k => (miss k).card) (Finset.mem_univ i)
  have hy := Finset.add_sum_erase ((Finset.univ : Finset ι).erase i) (fun k => (miss k).card)
    (show j ∈ (Finset.univ : Finset ι).erase i by simp [distinct.symm])
  change (miss j).card + (∑ k ∈ other, (miss k).card) = _ at hy
  rw [Finset.card_univ] at hUnion
  omega

theorem avoid_with_overlap {A ι : Type} [Fintype A] [Nonempty A] [Fintype ι]
    {Y : ι → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)]
    (read : ∀ k, A → Y k) (bad : ∀ k, Finset (Y k)) (sizes weights : ι → Nat) (D : Nat)
    (uniform : ∀ k y, ((Finset.univ : Finset A).filter (fun x => read k x = y)).card = sizes k)
    (scaled : ∀ k, Fintype.card (Y k) * weights k = D)
    (i j : ι) (distinct : i ≠ j) (jointSize jointWeight : Nat)
    (joint : ∀ y : Y i × Y j, ((Finset.univ : Finset A).filter
      (fun x => (read i x,read j x) = y)).card = jointSize)
    (jointScale : (Fintype.card (Y i) * Fintype.card (Y j)) * jointWeight = D)
    (room : ∑ k, (bad k).card * weights k < D + ((bad i).card * (bad j).card) * jointWeight) :
    ∃ x : A, ∀ k, read k x ∉ bad k := by
  classical
  let misses (k : ι) := (Finset.univ : Finset A).filter fun x => read k x ∈ bad k
  by_contra noGood
  have every (x : A) : ∃ k, x ∈ misses k := by
    by_contra no
    apply noGood
    exact ⟨x,fun k badK => no ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,badK⟩⟩⟩
  have cover := cover_overlap misses i j distinct every
  have single (k : ι) : (misses k).card * D = Fintype.card A * ((bad k).card * weights k) :=
    scaled_preimage (read k) (bad k) (sizes k) (weights k) D (uniform k) (scaled k)
  have jointDenom : Fintype.card (Y i × Y j) * jointWeight = D := by
    rw [Fintype.card_prod,jointScale]
  have pair := scaled_preimage (fun x => (read i x, read j x)) ((bad i) ×ˢ (bad j))
    jointSize jointWeight D joint jointDenom
  have same : ((Finset.univ : Finset A).filter (fun x => (read i x,read j x) ∈ (bad i) ×ˢ (bad j))) =
      misses i ∩ misses j := by
    ext x
    simp [misses]
  rw [same,Finset.card_product] at pair
  have hits := Nat.mul_le_mul_right D cover
  rw [Nat.add_mul,pair,Finset.sum_mul] at hits
  simp only [single,← Finset.mul_sum,← Nat.mul_add] at hits
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left room Fintype.card_pos)) hits

end BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass
