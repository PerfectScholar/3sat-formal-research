import AffineConditionalWitnesses

/-! Exact law queries impose a sharp radius and an output-size bound on reusable witness sets. -/
namespace BooleanWitnessAlgebra.Conditional

open AffinePivotDefect Finset

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

def coordinate (i : I) : Form I := AffineMap.proj (k := F₂) i

def pin (i : I) (b : F₂) : Form I := coordinate i - AffineMap.const F₂ _ b

def project (positions : J ↪ I) (s : Finset I) : Finset J :=
  Finset.univ.filter fun i => positions i ∈ s

noncomputable def pins (positions : J ↪ I) (key : Finset J) : List (Form I) :=
  Finset.univ.toList.map fun i => pin (positions i) (bitVector key i)

omit [DecidableEq I] [Fintype I] in
@[simp] theorem pins_length (positions : J ↪ I) (key : Finset J) :
    (pins positions key).length = Fintype.card J := by simp [pins]

omit [Fintype I] in
theorem pins_exact (positions : J ↪ I) (key : Finset J) (s : Finset I) :
    On (pins positions key) (bitVector s) ↔ project positions s = key := by
  have law : On (pins positions key) (bitVector s) ↔
      ∀ i : J, bitVector s (positions i) = bitVector key i := by
    simp [On,pins,pin,coordinate,sub_eq_zero]
  rw [law,Finset.ext_iff]
  have bit : ∀ i : J, bitVector s (positions i) = bitVector key i ↔
      (positions i ∈ s ↔ i ∈ key) := by
    intro i
    by_cases a : positions i ∈ s <;> by_cases b : i ∈ key <;> simp [bitVector,a,b]
  simp [bit,project]

omit [Fintype I] in
theorem project_lift (positions : J ↪ I) (key : Finset J) :
    project positions (key.map positions) = key := by
  ext i
  simp [project]

def Reusable (k : Nat) (bank : Finset (Finset I)) : Prop :=
  ∀ guards : List (Form I), guards.length ≤ k → ∀ q : Form I,
    LawOn (bank : Set (Finset I)) guards q ↔ LawOn Set.univ guards q

omit [Fintype I] in
theorem reusable_card {bank : Finset (Finset I)} (positions : J ↪ I)
    (ready : Reusable (Fintype.card J) bank) : 2 ^ Fintype.card J ≤ bank.card := by
  have allKeys : bank.image (project positions) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro key
    by_contra missing
    let q : Form I := AffineMap.const F₂ _ 1
    have vacuous : LawOn (bank : Set (Finset I)) (pins positions key) q := by
      intro s used holds
      exact (missing (Finset.mem_image.mpr ⟨s,used,(pins_exact positions key s).mp holds⟩)).elim
    have entire := (ready _ (pins_length _ _).le q).mp vacuous
    have implied := entire (key.map positions) (Set.mem_univ _)
      ((pins_exact ..).mpr (project_lift positions key))
    exact one_ne_zero implied
  have size : (Finset.univ : Finset (Finset J)).card ≤ bank.card := by
    rw [← allKeys]
    exact Finset.card_image_le
  simpa only [Finset.card_univ,Fintype.card_finset] using size

theorem full_pinning_requires_all {bank : Finset (Finset I)}
    (ready : Reusable (Fintype.card I) bank) : bank = Finset.univ := by
  have lower := reusable_card (Function.Embedding.refl I) ready
  apply Finset.eq_univ_of_card
  simpa only [Fintype.card_finset] using lower.antisymm' (by
    simpa only [Fintype.card_finset] using Finset.card_le_univ bank)

theorem radius_sharp (k : Nat) :
    ∃ guards : List (Form (Option (Fin k))), guards.length = k ∧
      ∃ q : Form (Option (Fin k)),
        LawOn {s | s.card ≤ k} guards q ∧ ¬ LawOn Set.univ guards q := by
  classical
  let all : Finset (Fin k) := Finset.univ
  let pos : Fin k ↪ Option (Fin k) := Function.Embedding.some
  let q : Form (Option (Fin k)) := coordinate none
  refine ⟨pins pos all,by simp,q,?_,?_⟩
  · intro s within held
    have proj := (pins_exact pos all s).mp held
    have present : all.map pos ⊆ s := by
      intro t used
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp used
      have hit : i ∈ project pos s := proj.symm ▸ hi
      exact (Finset.mem_filter.mp hit).2
    have before : (all.map pos).card = k := by simp [all]
    have outside : (none : Option (Fin k)) ∉ s := by
      intro inside
      have no : (none : Option (Fin k)) ∉ all.map pos := by simp [pos]
      have large := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨inside,present⟩)
      rw [Finset.card_insert_of_notMem no,before] at large
      change s.card ≤ k at within
      omega
    simp [q,coordinate,bitVector,outside]
  · intro law
    have atTop : project pos (Finset.univ : Finset (Option (Fin k))) = all := by simp [project,all]
    have impossible := law Finset.univ (Set.mem_univ _) ((pins_exact pos all _).mpr atTop)
    simp [q,coordinate,bitVector] at impossible

end BooleanWitnessAlgebra.Conditional
