import AffineConditionalSyndromeFiberPairLinear

/-! Sum certified overlap credits when each new event has at most one earlier parent. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass

open scoped BigOperators

def prior (n t : Nat) : Finset (Fin n) := Finset.univ.filter fun i => i.val < t

private theorem prior_succ {n t : Nat} (h : t < n) :
    prior n (t+1) = insert (⟨t,h⟩ : Fin n) (prior n t) := by
  ext i
  simp only [prior,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
  omega

theorem ordered_union_bound {A : Type} [Fintype A] [DecidableEq A] {n : Nat}
    (events : Fin n → Finset A) (loss bonus : Fin n → Nat) (D : Nat)
    (scale : ∀ j, (events j).card * D = Fintype.card A * loss j)
    (covers : ∀ j, Fintype.card A * bonus j ≤
      ((prior n j.val).biUnion events ∩ events j).card * D) :
    ((Finset.univ : Finset (Fin n)).biUnion events).card * D + Fintype.card A * (∑ j, bonus j) ≤
      Fintype.card A * (∑ j, loss j) := by
  have estimate (t : Nat) (ht : t ≤ n) :
      ((prior n t).biUnion events).card * D + Fintype.card A * (∑ j ∈ prior n t, bonus j) ≤
        Fintype.card A * (∑ j ∈ prior n t, loss j) := by
    induction t with
    | zero => simp [prior]
    | succ t ih =>
      let j : Fin n := ⟨t,by omega⟩
      have priorH := ih (by omega)
      have picked : j ∉ prior n t := by simp [prior,j]
      have credit : Fintype.card A * bonus j ≤
          ((prior n t).biUnion events ∩ events j).card * D := covers j
      have stepEq : prior n (t+1) = insert j (prior n t) := prior_succ j.isLt
      rw [stepEq,Finset.biUnion_insert,Finset.sum_insert picked,Finset.sum_insert picked]
      have card := congrArg (· * D)
        (Finset.card_union_add_card_inter (events j) ((prior n t).biUnion events))
      rw [Finset.inter_comm] at card
      simp only [Nat.add_mul,scale j] at card
      simp only [Nat.mul_add]
      omega
  have full : prior n n = Finset.univ := by
    ext i
    simp [prior]
  have atEnd := estimate n le_rfl
  rwa [full] at atEnd

theorem avoid_with_forest {A : Type} [Fintype A] [Nonempty A] {n : Nat}
    {Y : Fin n → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)]
    (read : ∀ k, A → Y k) (bad : ∀ k, Finset (Y k)) (sizes weight bonus : Fin n → Nat) (D : Nat)
    (uniform : ∀ k y, ((Finset.univ : Finset A).filter (fun x => read k x = y)).card = sizes k)
    (scaled : ∀ k, Fintype.card (Y k) * weight k = D)
    (parent : ∀ j, bonus j = 0 ∨ ∃ i : Fin n, i.val < j.val ∧
      ∃ W area : Nat,
        (∀ y : Y i × Y j, ((Finset.univ : Finset A).filter (fun x => (read i x,read j x) = y)).card = area) ∧
        (Fintype.card (Y i) * Fintype.card (Y j)) * W = D ∧
        bonus j = (bad i).card * (bad j).card * W)
    (room : ∑ k, (bad k).card * weight k < D + ∑ j, bonus j) :
    ∃ x : A, ∀ k, read k x ∉ bad k := by
  classical
  let events (k : Fin n) : Finset A := (Finset.univ : Finset A).filter fun x => read k x ∈ bad k
  have scale (j : Fin n) : (events j).card * D = Fintype.card A * ((bad j).card * weight j) :=
    scaled_preimage (read j) (bad j) (sizes j) (weight j) D (uniform j) (scaled j)
  have overlap (j : Fin n) : Fintype.card A * bonus j ≤
      ((prior n j.val).biUnion events ∩ events j).card * D := by
    rcases parent j with zero | ⟨i,earlier,W,area,joint,denom,value⟩
    · simp [zero]
    have div : Fintype.card (Y i × Y j) * W = D := by rw [Fintype.card_prod,denom]
    have factor := scaled_preimage (fun x => (read i x,read j x)) ((bad i) ×ˢ (bad j))
      area W D joint div
    have same : ((Finset.univ : Finset A).filter (fun x => (read i x,read j x) ∈ (bad i) ×ˢ (bad j))) =
        events i ∩ events j := by
      ext x
      simp [events]
    rw [same,Finset.card_product,← value] at factor
    rw [← factor]
    apply Nat.mul_le_mul_right
    apply Finset.card_le_card
    intro x used
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp used
    have parentIn : i ∈ prior n j.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _,earlier⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,parentIn,hi⟩,hj⟩
  have limit := ordered_union_bound events (fun j => (bad j).card * weight j) bonus D scale overlap
  by_contra badAll
  have full : (Finset.univ : Finset (Fin n)).biUnion events = (Finset.univ : Finset A) := by
    apply Finset.eq_univ_of_forall
    intro x
    have misses : ∃ k, read k x ∈ bad k := by
      by_contra none
      exact badAll ⟨x,fun k conflict => none ⟨k,conflict⟩⟩
    obtain ⟨j,hj⟩ := misses
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  rw [full,Finset.card_univ,← Nat.mul_add] at limit
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left room Fintype.card_pos)) limit

end BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass
