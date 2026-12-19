import ResidualScopePartialPinRank

/-! The union of two Boolean coordinate cubes has an exact affine summary in three cases. -/
namespace CanonicalResidual.PinSummary.ClauseHull

abbrev Bits (I : Type) := I → Field

def cube {I : Type} (s : Finset I) (a : Bits I) : AffineSubspace Field (Bits I) where
  carrier := {x | ∀ i ∈ s, x i = a i}
  smul_vsub_vadd_mem' c x y z hx hy hz := by
    intro i used
    change c * (x i - y i) + z i = a i
    rw [hx i used,hy i used,hz i used,sub_self,mul_zero,zero_add]

theorem mem_cube {I : Type} {s : Finset I} {a x : Bits I} :
    x ∈ cube s a ↔ ∀ i ∈ s, x i = a i := Iff.rfl

theorem own_cube {I : Type} (s : Finset I) (a : Bits I) : a ∈ cube s a :=
  fun _ _ => rfl

private theorem field_one {x : Field} : x = 0 ∨ x = 1 :=
  (show ∀ q : Field, q = 0 ∨ q = 1 by decide) x

private theorem flip_ne (x : Field) : x + 1 ≠ x :=
  (show ∀ q : Field, q + 1 ≠ q by decide) x

theorem cube_le_iff {I : Type} [DecidableEq I] (s t : Finset I) (a b : Bits I) :
    cube s a ≤ cube t b ↔ ∀ i ∈ t, i ∈ s ∧ a i = b i := by
  constructor
  · intro le i hi
    have same : a i = b i := le (own_cube s a) i hi
    refine ⟨?_,same⟩
    by_contra absent
    let shifted := Function.update a i (a i + 1)
    have keep : shifted ∈ cube s a := by
      intro j hj
      have different : j ≠ i := fun eq => absent (by simpa only [← eq] using hj)
      simp [shifted,different]
    have alleged := le keep i hi
    change Function.update a i (a i + 1) i = b i at alleged
    rw [Function.update_self,← same] at alleged
    exact flip_ne _ alleged
  · intro check _ h i hi
    have ⟨used,same⟩ := check i hi
    exact (h i used).trans same

def failing {I : Type} (s t : Finset I) (a b : Bits I) : Set (Bits I) :=
  (↑(cube s a) : Set (Bits I)) ∪ (↑(cube t b) : Set (Bits I))

private def pick {A : Type} (flag : Bool) (a b : A) : A := if flag then a else b

private theorem pick_three (p q r : Bool) (a b : Field) :
    pick p a b - pick q a b + pick r a b = pick ((p != q) != r) a b :=
  (show ∀ (p q r : Bool) (a b : Field),
    pick p a b - pick q a b + pick r a b = pick ((p != q) != r) a b by decide) p q r a b

private theorem union_choices {I : Type} (s : Finset I) (a b x : Bits I) :
    x ∈ failing s s a b ↔ ∃ flag : Bool, x ∈ cube s (pick flag a b) := by
  constructor
  · rintro (ha | hb)
    · exact ⟨true,ha⟩
    · exact ⟨false,hb⟩
  · rintro ⟨flag,yes⟩
    cases flag
    · exact Or.inr yes
    · exact Or.inl yes

def sameScopeUnion {I : Type} (s : Finset I) (a b : Bits I) : AffineSubspace Field (Bits I) where
  carrier := failing s s a b
  smul_vsub_vadd_mem' c x y z hx hy hz := by
    rcases field_one (x := c) with eq | eq
    · subst c
      simpa using hz
    · subst c
      obtain ⟨p,px⟩ := (union_choices s a b x).mp hx
      obtain ⟨q,qy⟩ := (union_choices s a b y).mp hy
      obtain ⟨r,rz⟩ := (union_choices s a b z).mp hz
      apply (union_choices s a b _).mpr
      refine ⟨(p != q) != r,fun i used => ?_⟩
      change (1 : Field) * (x i - y i) + z i = pick ((p != q) != r) a b i
      rw [one_mul,px i used,qy i used,rz i used]
      have point (f : Bool) : pick f a b i = pick f (a i) (b i) := by cases f <;> rfl
      simp only [point,pick_three]

private theorem asymmetric_escape {I : Type} [DecidableEq I] {s t : Finset I} {a b : Bits I}
    (distinct : ¬ t ⊆ s) (noIncl : ¬ cube t b ≤ cube s a) :
    ∃ w : Bits I, w ∈ affineSpan Field (failing s t a b) ∧ w ∉ failing s t a b := by
  classical
  have name : ∃ i ∈ t, i ∉ s := by
    by_contra none
    exact distinct (fun i seen => by
      by_contra away
      exact none ⟨i,seen,away⟩)
  obtain ⟨i,forced,free⟩ := name
  have fail : ∃ y : Bits I, y ∈ cube t b ∧ y ∉ cube s a := by
    by_contra none
    exact noIncl (fun y hy => by
      by_contra away
      exact none ⟨y,hy,away⟩)
  obtain ⟨y,hy,notA⟩ := fail
  let moved := Function.update a i (a i + 1)
  have remain : moved ∈ cube s a := by
    intro j hj
    have different : j ≠ i := fun eq => free (by simpa only [← eq] using hj)
    simp [moved,different]
  let w : Bits I := moved - a + y
  let span := affineSpan Field (failing s t a b)
  have put (v : Bits I) (yes : v ∈ failing s t a b) : v ∈ span := subset_affineSpan Field _ yes
  refine ⟨w,?_,?_⟩
  · change w ∈ span
    have inSpan := span.smul_vsub_vadd_mem (1 : Field) (put moved (Or.inl remain))
      (put a (Or.inl (own_cube s a))) (put y (Or.inr hy))
    simpa only [one_smul,vsub_eq_sub,vadd_eq_add,w] using inSpan
  · intro any
    rcases any with inA | inB
    · apply notA
      intro j hj
      have keep : moved j = a j := remain j hj
      have required : moved j - a j + y j = a j := inA j hj
      simpa only [keep,sub_self,zero_add] using required
    · have required : moved i - a i + y i = b i := inB i forced
      have toggle : moved i - a i = 1 := by simp [moved,add_sub_cancel_left]
      exact flip_ne (b i) (by simpa only [toggle,hy i forced,add_comm] using required)

theorem union_escape {I : Type} [DecidableEq I] {s t : Finset I} {a b : Bits I}
    (different : s ≠ t) (notLeft : ¬ cube s a ≤ cube t b) (notRight : ¬ cube t b ≤ cube s a) :
    ∃ w : Bits I, w ∈ affineSpan Field (failing s t a b) ∧ w ∉ failing s t a b := by
  classical
  by_cases sub : t ⊆ s
  · have other : ¬ s ⊆ t := fun back => different (Finset.Subset.antisymm back sub)
    have reversed := asymmetric_escape other notLeft
    simpa only [failing,Set.union_comm] using reversed
  · exact asymmetric_escape sub notRight

theorem union_span_exact_iff {I : Type} [DecidableEq I] (s t : Finset I) (a b : Bits I) :
    (↑(affineSpan Field (failing s t a b)) : Set (Bits I)) = failing s t a b ↔
      s = t ∨ cube s a ≤ cube t b ∨ cube t b ≤ cube s a := by
  constructor
  · intro eq
    by_contra no
    push Not at no
    obtain ⟨w,has,miss⟩ := union_escape no.1 no.2.1 no.2.2
    exact miss (eq ▸ has)
  · rintro (rfl | yes | yes)
    · change (↑(affineSpan Field (↑(sameScopeUnion s a b) : Set (Bits I))) : Set (Bits I)) =
        (↑(sameScopeUnion s a b) : Set (Bits I))
      rw [AffineSubspace.affineSpan_coe]
    · have h : failing s t a b = (↑(cube t b) : Set (Bits I)) := Set.union_eq_right.mpr yes
      rw [h,AffineSubspace.affineSpan_coe]
    · have h : failing s t a b = (↑(cube s a) : Set (Bits I)) := Set.union_eq_left.mpr yes
      rw [h,AffineSubspace.affineSpan_coe]

end CanonicalResidual.PinSummary.ClauseHull
