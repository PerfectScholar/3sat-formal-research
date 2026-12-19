import ResidualScopePinSummaryRank
import ResidualScopeMomentConditioning

/-! The affine hull is exactly the joint odd-list moment summary used for conditioning. -/
namespace CanonicalResidual.PinSummary

open scoped BigOperators
open NAE.QuadraticMoments (weighted)

def encodeBit (b : Bool) : Field := if b then 1 else 0

private theorem encodeBit_injective : Function.Injective encodeBit := by
  intro b c same
  cases b <;> cases c <;> simp [encodeBit] at same ⊢

private theorem encodeBit_add (a b : Bool) : encodeBit (a + b) = encodeBit a + encodeBit b := by
  cases a <;> cases b <;> decide

theorem encodeBit_weighted {A : Type} (f : A → Bool) (xs : List A) :
    encodeBit (weighted f xs) = (xs.map (fun a => encodeBit (f a))).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [weighted,List.map_cons,List.sum_cons,encodeBit_add] at ih ⊢
    rw [ih]

def liftBits {A B : Type} (f : A → B → Bool) : Features A B :=
  fun a i => encodeBit (f a i)

def oddSummary {A B : Type} (f : A → B → Bool) (rows : Set A) : Set (B → Bool) :=
  {m | ∃ xs : List A, weighted (fun _ => true) xs = true ∧
    (∀ a ∈ xs, a ∈ rows) ∧ ∀ i, weighted (fun a => f a i) xs = m i}

theorem odd_summary_exact {A B : Type} (f : A → B → Bool) (rows : Set A) (m : B → Bool) :
    (fun i => encodeBit (m i)) ∈ summary (liftBits f) rows ↔ m ∈ oddSummary f rows := by
  classical
  change _ ↔ ∃ xs : List A, _
  constructor
  · intro h
    obtain ⟨s,w,within,total,center⟩ := eq_affineCombination_of_mem_affineSpan_image h
    let xs := (s.filter (fun a => w a = 1)).toList
    have sumOnes (g : A → Field) : (xs.map g).sum = ∑ a ∈ s, w a * g a := by
      change ((s.filter (fun a => w a = 1)).toList.map g).sum = _
      rw [Finset.sum_map_toList,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      have two : ∀ t : Field, t = 0 ∨ t = 1 := by decide
      rcases two (w a) with zero | one
      · simp [zero]
      · simp [one]
    refine ⟨xs,encodeBit_injective ?_,?_,fun i => encodeBit_injective ?_⟩
    · rw [encodeBit_weighted,sumOnes]
      simpa [encodeBit] using total
    · intro a used
      have seen : a ∈ s.filter (fun a => w a = 1) := Finset.mem_toList.mp used
      exact within (Finset.mem_filter.mp seen).1
    · rw [encodeBit_weighted,sumOnes]
      rw [s.affineCombination_eq_linear_combination _ _ total] at center
      have read := congrFun center i
      simpa [Finset.sum_apply,liftBits,Pi.smul_apply,smul_eq_mul] using read.symm
  · rintro ⟨xs,odd,within,known⟩
    let pts : Fin xs.length → B → Field := fun j => liftBits f xs[j.val]
    let w : Fin xs.length → Field := fun _ => 1
    have mass : ∑ j, w j = 1 := by
      change ∑ _j : Fin xs.length, (1 : Field) = 1
      rw [show (∑ _j : Fin xs.length, (1 : Field)) = (xs.map (fun _ => encodeBit true)).sum from
        Fin.sum_univ_fun_getElem xs (fun _ => encodeBit true),← encodeBit_weighted,odd]
      rfl
    have inside := affineCombination_mem_affineSpan (s := Finset.univ) mass pts
    have withinRange : Set.range pts ⊆ liftBits f '' rows := by
      rintro _ ⟨j,rfl⟩
      exact ⟨xs[j.val],within _ (List.getElem_mem _),rfl⟩
    have target : Finset.univ.affineCombination Field pts w = fun i => encodeBit (m i) := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ mass]
      funext i
      rw [Finset.sum_apply]
      simp only [pts,liftBits,Pi.smul_apply,w,one_smul]
      rw [Fin.sum_univ_fun_getElem xs (fun a => encodeBit (f a i)),← encodeBit_weighted,known i]
    rw [← target]
    exact affineSpan_mono Field withinRange inside

theorem odd_summary_congr {A B : Type} (f : A → B → Bool) {r s : Set A}
    (eq : summary (liftBits f) r = summary (liftBits f) s) : oddSummary f r = oddSummary f s := by
  ext m
  rw [← odd_summary_exact,← odd_summary_exact,eq]

end CanonicalResidual.PinSummary
