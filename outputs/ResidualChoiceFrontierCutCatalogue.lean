import ResidualChoiceFrontierOrderSolver
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-! A bounded cut is encoded by its boundary and the processed factors incident to it. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.CutCatalogue

open Finset Relation
open scoped BigOperators

abbrev Scopes (n : Nat) := Fin n → Finset Nat
abbrev Cut (n : Nat) := Finset (Fin n)

def uses {n : Nat} (h : Scopes n) (s : Cut n) : Finset Nat := s.biUnion h

def boundary {n : Nat} (h : Scopes n) (s : Cut n) : Finset Nat := uses h s ∩ uses h sᶜ

def incident {n : Nat} (h : Scopes n) (v : Nat) : Cut n := univ.filter fun i => v ∈ h i

def touched {n : Nat} (h : Scopes n) (b : Finset Nat) : Cut n := b.biUnion (incident h)

def Overlap {n : Nat} (h : Scopes n) (b : Finset Nat) (i j : Fin n) : Prop :=
  ((h i ∩ h j) \ b).Nonempty

instance {n : Nat} (h : Scopes n) (b : Finset Nat) : DecidableRel (Overlap h b) :=
  fun i j => inferInstanceAs (Decidable ((h i ∩ h j) \ b).Nonempty)

def Connected {n : Nat} (h : Scopes n) : Prop :=
  ∀ i j, ReflTransGen (Overlap h ∅) i j

private theorem mem_touched {n : Nat} {h : Scopes n} {b : Finset Nat} {i : Fin n} :
    i ∈ touched h b ↔ ∃ v ∈ b,v ∈ h i := by
  simp [touched,incident]

private theorem overlap_iff {n : Nat} {h : Scopes n} {b : Finset Nat} {i j : Fin n} :
    Overlap h b i j ↔ ∃ v ∈ h i,v ∈ h j ∧ v ∉ b := by
  simp only [Overlap,Finset.Nonempty,mem_sdiff,mem_inter]
  aesop

private theorem overlap_flip {n : Nat} {h : Scopes n} {b : Finset Nat} {i j : Fin n}
    (e : Overlap h b i j) : Overlap h b j i := by
  obtain ⟨v,hi,hj,hb⟩ := overlap_iff.mp e
  exact overlap_iff.mpr ⟨v,hj,hi,hb⟩

private theorem path_flip {n : Nat} {h : Scopes n} {b : Finset Nat} {i j : Fin n}
    (p : ReflTransGen (Overlap h b) i j) : ReflTransGen (Overlap h b) j i := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.head (overlap_flip e)

section Expansion

variable {X : Type} [Fintype X] [DecidableEq X]

def expand (r : X → X → Prop) [DecidableRel r] (s : Finset X) : Finset X :=
  s ∪ s.biUnion fun i => univ.filter (r i)

theorem mem_expand {r : X → X → Prop} [DecidableRel r] {s : Finset X} {j : X} :
    j ∈ expand r s ↔ j ∈ s ∨ ∃ i ∈ s,r i j := by
  simp [expand]

def close (r : X → X → Prop) [DecidableRel r] (s : Finset X) : Finset X :=
  (expand r)^[Fintype.card X] s

private theorem fixed_after {r : X → X → Prop} [DecidableRel r] {m : Nat} {s : Finset X}
    (enough : Fintype.card X ≤ m+s.card) :
    expand r ((expand r)^[m] s) = (expand r)^[m] s := by
  induction m generalizing s with
  | zero =>
    change expand r s = s
    symm
    apply eq_of_subset_of_card_le (fun j hj => mem_expand.mpr (Or.inl hj))
    exact (card_le_univ _).trans (by simpa using enough)
  | succ m ih =>
    by_cases same : expand r s = s
    · rw [Function.iterate_fixed same,same]
    · have sub : s ⊂ expand r s := lt_of_le_of_ne (fun i hi => mem_expand.mpr (Or.inl hi)) (Ne.symm same)
      have grow := card_lt_card sub
      rw [Function.iterate_succ_apply]
      exact ih (s := expand r s) (by omega)

theorem close_fixed (r : X → X → Prop) [DecidableRel r] (s : Finset X) :
    expand r (close r s) = close r s := fixed_after (by omega)

theorem mem_close {r : X → X → Prop} [DecidableRel r] {s : Finset X} {j : X} :
    j ∈ close r s ↔ ∃ i ∈ s, ReflTransGen r i j := by
  have sound (m : Nat) (j : X) (found : j ∈ (expand r)^[m] s) :
      ∃ i ∈ s, ReflTransGen r i j := by
    induction m generalizing j with
    | zero => exact ⟨j,found,.refl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply'] at found
      rcases mem_expand.mp found with old | ⟨a,ha,edge⟩
      · exact ih j old
      · obtain ⟨i,hi,path⟩ := ih a ha
        exact ⟨i,hi,path.tail edge⟩
  have keep (m : Nat) : s ⊆ (expand r)^[m] s := by
    induction m with
    | zero => exact Subset.rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact fun i hi => mem_expand.mpr (Or.inl (ih hi))
  refine ⟨sound _ j,?_⟩
  rintro ⟨i,hi,path⟩
  induction path with
  | refl => exact keep _ hi
  | tail _ edge ih =>
    rw [← close_fixed r s]
    exact mem_expand.mpr (Or.inr ⟨_,ih,edge⟩)

end Expansion

theorem no_cross_outside {n : Nat} (h : Scopes n) (s : Cut n) {i j : Fin n}
    (inside : i ∈ s) (edge : Overlap h (boundary h s) i j) : j ∈ s := by
  by_contra outside
  obtain ⟨v,hi,hj,excluded⟩ := overlap_iff.mp edge
  exact excluded (mem_inter.mpr
    ⟨mem_biUnion.mpr ⟨i,inside,hi⟩,mem_biUnion.mpr ⟨j,mem_compl.mpr outside,hj⟩⟩)

private theorem path_stays {n : Nat} (h : Scopes n) (s : Cut n) {i j : Fin n}
    (inside : i ∈ s) (path : ReflTransGen (Overlap h (boundary h s)) i j) : j ∈ s := by
  induction path with
  | refl => exact inside
  | tail _ e ih => exact no_cross_outside h s ih e

private theorem path_to_touch {n : Nat} {h : Scopes n} {b : Finset Nat} {i j : Fin n}
    (target : j ∈ touched h b) (p : ReflTransGen (Overlap h ∅) i j) :
    ∃ t ∈ touched h b, ReflTransGen (Overlap h b) i t := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact ⟨j,target,.refl⟩
  | @head i k e _ ih =>
    obtain ⟨v,hi,hk,_⟩ := overlap_iff.mp e
    by_cases seen : v ∈ b
    · exact ⟨i,mem_touched.mpr ⟨v,seen,hi⟩,.refl⟩
    · obtain ⟨t,ht,walk⟩ := ih
      exact ⟨t,ht,walk.head (overlap_iff.mpr ⟨v,hi,hk,seen⟩)⟩

theorem recover_cut {n : Nat} {h : Scopes n} (connected : Connected h) (s : Cut n)
    (nonempty : (boundary h s).Nonempty) :
    close (Overlap h (boundary h s)) (s ∩ touched h (boundary h s)) = s := by
  obtain ⟨v,hv⟩ := nonempty
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_inter.mp hv).1
  have entry : j ∈ touched h (boundary h s) := mem_touched.mpr ⟨v,hv,hj⟩
  ext i
  constructor
  · intro found
    obtain ⟨t,seed,path⟩ := mem_close.mp found
    exact path_stays h s (mem_inter.mp seed).1 path
  · intro inside
    obtain ⟨t,ht,path⟩ := path_to_touch entry (connected i j)
    exact mem_close.mpr ⟨t,mem_inter.mpr ⟨path_stays h s inside path,ht⟩,path_flip path⟩

theorem same_code {n : Nat} {h : Scopes n} (connected : Connected h) {s t : Cut n}
    (same : boundary h s = boundary h t) (nonempty : (boundary h s).Nonempty)
    (sameSeeds : s ∩ touched h (boundary h s) = t ∩ touched h (boundary h t)) : s = t := by
  rw [← recover_cut connected s nonempty,← recover_cut connected t (same ▸ nonempty),sameSeeds,same]

theorem empty_boundary {n : Nat} {h : Scopes n} (connected : Connected h) (s : Cut n)
    (empty : boundary h s = ∅) : s = ∅ ∨ s = univ := by
  by_cases none : s = ∅
  · exact Or.inl none
  · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr none
    refine Or.inr (eq_univ_of_forall fun j => path_stays h s hi ?_)
    rw [empty]
    exact connected i j

theorem closure_boundary {n : Nat} (h : Scopes n) (b : Finset Nat) (seed : Cut n) :
    boundary h (close (Overlap h b) seed) ⊆ b := by
  let s := close (Overlap h b) seed
  intro v hv
  by_contra outside
  obtain ⟨i,hi,occI⟩ := mem_biUnion.mp (mem_inter.mp hv).1
  obtain ⟨j,hj,occJ⟩ := mem_biUnion.mp (mem_inter.mp hv).2
  have edge : Overlap h b i j := overlap_iff.mpr ⟨v,occI,occJ,outside⟩
  obtain ⟨t,ht,path⟩ := mem_close.mp hi
  exact (mem_compl.mp hj) (mem_close.mpr ⟨t,ht,path.tail edge⟩)

def choices (base : Finset Nat) (cap : Nat) : Finset (Finset Nat) :=
  (range (cap+1)).biUnion fun k => base.powersetCard k

theorem mem_choices {base b : Finset Nat} {cap : Nat} :
    b ∈ choices base cap ↔ b ⊆ base ∧ b.card ≤ cap := by
  constructor
  · intro found
    obtain ⟨k,hk,listed⟩ := mem_biUnion.mp found
    obtain ⟨subset,rfl⟩ := mem_powersetCard.mp listed
    exact ⟨subset,by have := mem_range.mp hk; omega⟩
  · rintro ⟨subset,small⟩
    exact mem_biUnion.mpr ⟨b.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨subset,rfl⟩⟩

abbrev Code (n : Nat) := Finset Nat × Cut n

def codes {n : Nat} (h : Scopes n) (cap : Nat) : Finset (Code n) :=
  (choices (uses h univ) cap).biUnion fun b => (touched h b).powerset.image (Prod.mk b)

def decode {n : Nat} (h : Scopes n) (q : Code n) : Cut n := close (Overlap h q.1) q.2

def catalogue {n : Nat} (h : Scopes n) (cap : Nat) : Finset (Cut n) :=
  insert ∅ (insert univ ((codes h cap).image (decode h)))

private theorem boundary_scope {n : Nat} (h : Scopes n) (s : Cut n) : boundary h s ⊆ uses h univ := by
  intro v hv
  obtain ⟨i,_,used⟩ := mem_biUnion.mp (mem_inter.mp hv).1
  exact mem_biUnion.mpr ⟨i,mem_univ _,used⟩

theorem catalogue_sound {n : Nat} {h : Scopes n} {cap : Nat} {s : Cut n}
    (found : s ∈ catalogue h cap) : (boundary h s).card ≤ cap := by
  simp only [catalogue,mem_insert,mem_image] at found
  rcases found with rfl | rfl | ⟨⟨b,seed⟩,offered,rfl⟩
  · simp [boundary,uses]
  · simp [boundary,uses]
  · obtain ⟨c,small,same⟩ := mem_biUnion.mp offered
    obtain ⟨t,_,eq⟩ := mem_image.mp same
    have eqB : c = b := congrArg Prod.fst eq
    subst c
    exact (card_le_card (closure_boundary h b seed)).trans (mem_choices.mp small).2

theorem catalogue_complete {n : Nat} {h : Scopes n} (connected : Connected h)
    {cap : Nat} {s : Cut n} (small : (boundary h s).card ≤ cap) : s ∈ catalogue h cap := by
  by_cases empty : boundary h s = ∅
  · rcases empty_boundary connected s empty with rfl | rfl <;> simp [catalogue]
  · let b := boundary h s
    let seed := s ∩ touched h b
    have fits : b ∈ choices (uses h univ) cap := mem_choices.mpr ⟨boundary_scope h s,small⟩
    have subset : seed ⊆ touched h b := inter_subset_right
    have encoded : (b,seed) ∈ codes h cap :=
      mem_biUnion.mpr ⟨b,fits,mem_image.mpr ⟨seed,mem_powerset.mpr subset,rfl⟩⟩
    have unfolded : decode h (b,seed) = s := recover_cut connected s (nonempty_iff_ne_empty.mpr empty)
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨(b,seed),encoded,unfolded⟩))

theorem catalogue_iff {n : Nat} {h : Scopes n} (connected : Connected h)
    (cap : Nat) (s : Cut n) : s ∈ catalogue h cap ↔ (boundary h s).card ≤ cap :=
  ⟨catalogue_sound,catalogue_complete connected⟩

theorem touched_bound {n : Nat} (h : Scopes n) (b : Finset Nat) {degree : Nat}
    (bounded : ∀ v ∈ b,(incident h v).card ≤ degree) : (touched h b).card ≤ b.card*degree := by
  calc
    (touched h b).card ≤ ∑ v ∈ b,(incident h v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ b,degree := sum_le_sum bounded
    _ = b.card*degree := by simp

theorem choices_bound (base : Finset Nat) (cap : Nat) :
    (choices base cap).card ≤ (cap+1)*(base.card+1)^cap := by
  calc
    (choices base cap).card ≤ ∑ k ∈ range (cap+1),(base.powersetCard k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ range (cap+1),(base.card+1)^cap := by
      apply sum_le_sum
      intro k hk
      have small : k ≤ cap := by have := mem_range.mp hk; omega
      rw [card_powersetCard]
      exact (Nat.choose_le_pow ..).trans
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) small))
    _ = _ := by simp

theorem codes_bound {n : Nat} (h : Scopes n) (cap degree : Nat)
    (bounded : ∀ v,(incident h v).card ≤ degree) :
    (codes h cap).card ≤ ((cap+1)*((uses h univ).card+1)^cap)*2^(cap*degree) := by
  let offer := choices (uses h univ) cap
  have perBoundary (b : Finset Nat) (hb : b ∈ offer) :
      ((touched h b).powerset.image (Prod.mk b)).card ≤ 2^(cap*degree) := by
    have fit := (mem_choices.mp hb).2
    have degreeBound := (touched_bound h b (fun v _ => bounded v)).trans (Nat.mul_le_mul_right _ fit)
    exact card_image_le.trans (by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) degreeBound)
  calc
    (codes h cap).card ≤ ∑ b ∈ offer,((touched h b).powerset.image (Prod.mk b)).card := card_biUnion_le
    _ ≤ ∑ _b ∈ offer,2^(cap*degree) := sum_le_sum perBoundary
    _ = offer.card*2^(cap*degree) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (choices_bound _ _)

theorem catalogue_bound {n : Nat} (h : Scopes n) (cap degree : Nat)
    (bounded : ∀ v,(incident h v).card ≤ degree) :
    (catalogue h cap).card ≤ 2 + ((cap+1)*((uses h univ).card+1)^cap)*2^(cap*degree) := by
  have first := card_insert_le (a := (∅ : Cut n)) (s := insert univ ((codes h cap).image (decode h)))
  have second := card_insert_le (a := (univ : Cut n)) (s := (codes h cap).image (decode h))
  have images : ((codes h cap).image (decode h)).card ≤ (codes h cap).card := card_image_le
  have size := codes_bound h cap degree bounded
  change (catalogue h cap).card ≤ _ at first
  omega

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.CutCatalogue
