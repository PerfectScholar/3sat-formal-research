import AffineConditionalSyndromeFiberForest

namespace BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass

open Cslib Cslib.BitString
open scoped BigOperators

theorem cover_fibre_forest {m : Nat} {gs : Blocks} (z : Word m) (inside : z ∈ span m gs.flatten)
    (wide : ∀ b ∈ gs, ∀ v ∈ b, v.length = m) (all : redundant gs = true)
    (allowed : ∀ j, Finset (LocalSpace m gs j)) (weight bonus : Fin gs.length → Nat) (D : Nat)
    (scale : ∀ k, Nat.card (LocalSpace m gs k) * weight k = D)
    (parents : ∀ j, bonus j = 0 ∨ ∃ i : Fin gs.length, i.val < j.val ∧
      ∃ W : Nat, pairRedundant gs (i.val,j.val) = true ∧
        (Nat.card (LocalSpace m gs i) * Nat.card (LocalSpace m gs j)) * W = D ∧
        bonus j = (Nat.card (LocalSpace m gs i) - (allowed i).card) *
          (Nat.card (LocalSpace m gs j) - (allowed j).card) * W)
    (room : ∑ k, (Nat.card (LocalSpace m gs k) - (allowed k).card) * weight k <
      D + ∑ j, bonus j) :
    ∃ v : Vectors m gs, sumMap m gs v = z ∧ ∀ k, v k ∈ allowed k := by
  classical
  let F := {v : Vectors m gs // sumMap m gs v = z}
  let _ (k : Fin gs.length) : Fintype (LocalSpace m gs k) := Fintype.ofFinite _
  let _ : Fintype F := Fintype.ofFinite _
  have inImage : z ∈ LinearMap.range (sumMap m gs) := by rwa [range_sum]
  obtain ⟨w,hw⟩ := LinearMap.mem_range.mp inImage
  let _ : Nonempty F := ⟨⟨w,hw⟩⟩
  let bad (k : Fin gs.length) : Finset (LocalSpace m gs k) := Finset.univ \ allowed k
  let sizes (k : Fin gs.length) := ((Finset.univ : Finset F).filter (fun x => x.val k = 0)).card
  have eqBad (k : Fin gs.length) : (bad k).card = Nat.card (LocalSpace m gs k) - (allowed k).card := by
    simp only [bad,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Nat.card_eq_fintype_card]
  have enough : ∑ k, (bad k).card * weight k < D + ∑ j, bonus j := by
    simpa only [eqBad] using room
  have s : ∀ k, Fintype.card (LocalSpace m gs k) * weight k = D := by
    simpa only [Nat.card_eq_fintype_card] using scale
  obtain ⟨v,admitted⟩ := avoid_with_forest (A := F) (fun k x => x.val k) bad sizes weight bonus D
    (fun k a => fibre_uniform z (kernel_variation wide all) k a) s (by
      intro j
      rcases parents j with zero | ⟨i,earlier,W,joint,scaled,value⟩
      · exact Or.inl zero
      have distinct : i ≠ j := fun e => (Nat.ne_of_lt earlier) (congrArg Fin.val e)
      let read : Vectors m gs →ₗ[Bool] LocalSpace m gs i × LocalSpace m gs j :=
        (LinearMap.proj i).prod (LinearMap.proj j)
      let both := ((Finset.univ : Finset F).filter (fun x => read x.val = 0)).card
      refine Or.inr ⟨i,earlier,W,both,?_,?_,?_⟩
      · intro y
        apply uniform_read read z _ y
        rintro ⟨a,b⟩
        obtain ⟨δ,h,eqI,eqJ⟩ := kernel_pair_variation wide distinct joint a b
        exact ⟨δ,h,Prod.ext eqI eqJ⟩
      · simpa only [Nat.card_eq_fintype_card] using scaled
      · simpa only [eqBad] using value) enough
  exact ⟨v.val,v.property,fun k => by
    simpa only [bad,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not] using admitted k⟩

end BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass
