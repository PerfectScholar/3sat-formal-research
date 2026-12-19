import ResidualScopePinSummaryThreeSAT

/-! Exact partial-pin queries expose a triangular family of row supports. -/
namespace CanonicalResidual.PinSummary.Partial

open scoped BigOperators

def HasHit {A : Type} (rows slice : Set A) : Prop := ∃ a ∈ rows, a ∈ slice

theorem insert_summary_eq_iff {A B : Type} (f : Features A B) (rows : Set A) (a : A) :
    summary f (insert a rows) = summary f rows ↔ f a ∈ summary f rows := by
  constructor
  · intro eq
    rw [← eq]
    exact subset_affineSpan Field _ ⟨a,Set.mem_insert _ _,rfl⟩
  · intro inside
    apply le_antisymm
    · apply affineSpan_le.mpr
      rintro _ ⟨b,used,rfl⟩
      rcases Set.mem_insert_iff.mp used with rfl | h
      · exact inside
      · exact subset_affineSpan Field _ ⟨b,h,rfl⟩
    · exact affineSpan_mono Field (Set.image_mono (Set.subset_insert _ _))

theorem decode_query_iff {A B : Type} (f : Features A B) (slice : Set A) :
    (∃ read : AffineSubspace Field (B → Field) → Prop, ∀ rows,
      read (summary f rows) ↔ HasHit rows slice) ↔
      ∀ a ∈ slice, f a ∉ summary f sliceᶜ := by
  constructor
  · rintro ⟨read,correct⟩ a yes inside
    have success := (correct (insert a sliceᶜ)).mpr ⟨a,Set.mem_insert _ _,yes⟩
    rw [(insert_summary_eq_iff f sliceᶜ a).mpr inside] at success
    obtain ⟨_,no,in_⟩ := (correct sliceᶜ).mp success
    exact no in_
  · intro separate
    refine ⟨fun h => ¬ h ≤ summary f sliceᶜ,fun rows => ?_⟩
    constructor
    · intro denied
      by_contra no
      have inside : rows ⊆ sliceᶜ := fun a ha yes => no ⟨a,ha,yes⟩
      exact denied (affineSpan_mono Field (Set.image_mono inside))
    · rintro ⟨a,ha,yes⟩ include_
      exact separate a yes (include_ (subset_affineSpan Field _ ⟨a,ha,rfl⟩))

def positive {n : Nat} (s : Finset (Fin n)) : Set (Row n) := {a | ∀ i ∈ s, a i = true}

def signed {n : Nat} (s : Finset (Fin n)) (b : Row n) : Set (Row n) := {a | ∀ i ∈ s, a i = b i}

def supportRow {n : Nat} (s : Finset (Fin n)) : Row n := fun i => decide (i ∈ s)

theorem supportRow_positive_iff {n : Nat} {s t : Finset (Fin n)} :
    supportRow s ∈ positive t ↔ t ⊆ s := by
  change (∀ i ∈ t, decide (i ∈ s) = true) ↔ ∀ i ∈ t, i ∈ s
  simp

abbrev SmallSupport (n k : Nat) := {s : Finset (Fin n) // s.card ≤ k}

theorem smallSupports_count (n k : Nat) :
    Fintype.card (SmallSupport n k) = Fintype.card (Monomial n k) + 1 := by
  let anchor : SmallSupport n k := ⟨∅,by simp⟩
  let equiv : {s : SmallSupport n k // s ≠ anchor} ≃ Monomial n k :=
    ⟨fun s => ⟨s.val.val,fun eq => s.property (Subtype.ext eq),s.val.property⟩,
      fun s => ⟨⟨s.val,s.property.2⟩,fun eq => s.property.1 (congrArg Subtype.val eq)⟩,
      fun _ => rfl,fun _ => rfl⟩
  have eq := Fintype.card_congr equiv
  rw [indicator_count anchor] at eq
  have pos := Fintype.card_pos_iff.mpr (show Nonempty (SmallSupport n k) from ⟨anchor⟩)
  omega

theorem monomial_count_choose (n k : Nat) :
    Fintype.card (Monomial n k) = ∑ j ∈ Finset.Icc 1 k, n.choose j := by
  classical
  let layer (j : Nat) := (Finset.univ : Finset (Fin n)).powersetCard j
  have apart : (↑(Finset.Icc 1 k) : Set Nat).PairwiseDisjoint layer := by
    intro i _ j _ different
    apply Finset.disjoint_left.mpr
    intro s hi hj
    exact different ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)
  have partition : ((Finset.univ : Finset (Finset (Fin n))).filter (fun s => s ≠ ∅ ∧ s.card ≤ k)) =
      (Finset.Icc 1 k).biUnion layer := by
    ext s
    simp only [layer,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion,Finset.mem_Icc,
      Finset.mem_powersetCard,Finset.subset_univ]
    constructor
    · rintro ⟨nonempty,bound⟩
      exact ⟨s.card,⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr nonempty),bound⟩,rfl⟩
    · rintro ⟨j,⟨nonempty,bound⟩,rfl⟩
      exact ⟨Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp nonempty),bound⟩
  rw [Fintype.card_subtype,partition,Finset.card_biUnion apart]
  simp [layer,Finset.card_powersetCard]

theorem support_independent {n k : Nat} {B : Type} (f : Features (Row n) B)
    (separate : ∀ s : SmallSupport n k, f (supportRow s.val) ∉ summary f (positive s.val)ᶜ) :
    AffineIndependent Field (fun s : SmallSupport n k => f (supportRow s.val)) := by
  classical
  let feature : Features (SmallSupport n k) B := fun s => f (supportRow s.val)
  change AffineIndependent Field feature
  apply affineIndependent_iff.mpr
  intro t w total zero a ha
  by_contra nz
  let active := t.filter (fun u => w u ≠ 0)
  have nonempty : active.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,nz⟩⟩
  obtain ⟨pivot,hpivot,maximal⟩ := Finset.exists_max_image active (fun s => s.val.card) nonempty
  have wpivot := (Finset.mem_filter.mp hpivot).2
  have mass : ∑ b ∈ active, w b = 0 := by
    calc
      _ = ∑ b ∈ t, w b := by
        rw [show active = t.filter (fun u => w u ≠ 0) from rfl,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro b _
        by_cases h : w b = 0 <;> simp [h]
      _ = 0 := total
  have moments : ∑ b ∈ active, w b • feature b = 0 := by
    calc
      _ = ∑ b ∈ t, w b • feature b := by
        rw [show active = t.filter (fun u => w u ≠ 0) from rfl,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro b _
        by_cases h : w b = 0 <;> simp [h]
      _ = 0 := zero
  have inside := span_erase_mem_of_relation feature w mass moments hpivot wpivot
  have onlyOutside : feature '' (↑(active.erase pivot) : Set (SmallSupport n k)) ⊆
      f '' (positive pivot.val)ᶜ := by
    rintro _ ⟨b,used,rfl⟩
    refine ⟨supportRow b.val,?_ ,rfl⟩
    intro yes
    have covers := supportRow_positive_iff.mp yes
    have le := maximal b (Finset.mem_of_mem_erase used)
    have same := Finset.eq_of_subset_of_card_le covers le
    exact Finset.ne_of_mem_erase used (Subtype.ext same.symm)
  exact separate pivot (affineSpan_mono Field onlyOutside inside)

theorem partial_coordinate_lower {n k : Nat} {B : Type} [Fintype B] (f : Features (Row n) B)
    (separate : ∀ s : SmallSupport n k, f (supportRow s.val) ∉ summary f (positive s.val)ᶜ) :
    Fintype.card (Monomial n k) ≤ Fintype.card B := by
  have independent := support_independent f separate
  have rank := independent.card_le_finrank_succ
  have bound := Submodule.finrank_le
    (vectorSpan Field (Set.range (fun s : SmallSupport n k => f (supportRow s.val))))
  rw [Module.finrank_pi] at bound
  rw [smallSupports_count] at rank
  omega

theorem partial_collision {n k : Nat} {B : Type} [Fintype B] (f : Features (Row n) B)
    (small : Fintype.card B < Fintype.card (Monomial n k)) :
    ∃ s : SmallSupport n k,
      summary f (insert (supportRow s.val) (positive s.val)ᶜ) = summary f (positive s.val)ᶜ := by
  classical
  by_contra no
  apply (not_le_of_gt small)
  exact partial_coordinate_lower f (fun s inside => no ⟨s,(insert_summary_eq_iff f _ _).mpr inside⟩)

end CanonicalResidual.PinSummary.Partial
