import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-! Exact existential projection across a conjunction with signed occurrences. -/

namespace PolarityProjection

open Finset

inductive NNF (I : Type) where
  | const (value : Bool)
  | lit (label : I) (polarity : Bool)
  | and (left right : NNF I)
  | or (left right : NNF I)

variable {I : Type} [DecidableEq I]

def NNF.eval (x : I → Bool) : NNF I → Bool
  | .const b => b
  | .lit v p => x v == p
  | .and l r => l.eval x && r.eval x
  | .or l r => l.eval x || r.eval x

def NNF.atoms : NNF I → Finset (I × Bool)
  | .const _ => ∅
  | .lit v p => {(v, p)}
  | .and l r | .or l r => l.atoms ∪ r.atoms

def NNF.scope (f : NNF I) : Finset I := f.atoms.image Prod.fst

/-- Variables used with opposite polarities in the two children. -/
def opposite (left right : Finset (I × Bool)) : Finset I :=
  (left.filter fun lit => (lit.1, !lit.2) ∈ right).image Prod.fst

def clashes (l r : NNF I) : Finset I :=
  opposite l.atoms r.atoms

theorem mem_opposite {left right : Finset (I × Bool)} {v : I} :
    v ∈ opposite left right ↔ ∃ p : Bool, (v, p) ∈ left ∧ (v, !p) ∈ right := by
  constructor
  · intro member
    obtain ⟨⟨label, p⟩, both, same⟩ := mem_image.mp member
    obtain ⟨left, right⟩ := mem_filter.mp both
    change label = v at same
    subst label
    exact ⟨p, left, right⟩
  · rintro ⟨p, left, right⟩
    exact mem_image.mpr ⟨(v, p), mem_filter.mpr ⟨left, right⟩, rfl⟩

theorem mem_clashes {l r : NNF I} {v : I} :
    v ∈ clashes l r ↔ ∃ p : Bool, (v, p) ∈ l.atoms ∧ (v, !p) ∈ r.atoms :=
  mem_opposite

theorem clashes_subset_left (l r : NNF I) : clashes l r ⊆ l.scope := by
  intro v member
  obtain ⟨p, left, _⟩ := mem_clashes.mp member
  exact mem_image.mpr ⟨(v, p), left, rfl⟩

theorem clashes_subset_right (l r : NNF I) : clashes l r ⊆ r.scope := by
  intro v member
  obtain ⟨p, _, right⟩ := mem_clashes.mp member
  exact mem_image.mpr ⟨(v, !p), right, rfl⟩

def Agree (fixed : Finset I) (x y : I → Bool) : Prop := ∀ v ∈ fixed, x v = y v

def Extends (f : NNF I) (fixed : Finset I) (env : I → Bool) : Prop :=
  ∃ x, Agree fixed x env ∧ f.eval x = true

def Demands (f : NNF I) (x : I → Bool) (v : I) (p : Bool) : Prop :=
  (v, p) ∈ f.atoms ∧ x v = p

theorem NNF.preserve_true (f : NNF I) (x y : I → Bool)
    (preserve : ∀ v p, Demands f x v p → y v = p)
    (holds : f.eval x = true) : f.eval y = true := by
  induction f with
  | const b => exact holds
  | lit v p =>
    apply beq_iff_eq.mpr
    exact preserve v p ⟨mem_singleton_self _, beq_iff_eq.mp holds⟩
  | and l r il ir =>
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp holds
    exact Bool.and_eq_true_iff.mpr
      ⟨il (fun v p h => preserve v p ⟨mem_union_left _ h.1, h.2⟩) left,
        ir (fun v p h => preserve v p ⟨mem_union_right _ h.1, h.2⟩) right⟩
  | or l r il ir =>
    apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp holds with left | right
    · exact Or.inl (il (fun v p h => preserve v p ⟨mem_union_left _ h.1, h.2⟩) left)
    · exact Or.inr (ir (fun v p h => preserve v p ⟨mem_union_right _ h.1, h.2⟩) right)

theorem extends_restrict (f : NNF I) (fixed : Finset I) (env : I → Bool) :
    Extends f fixed env ↔ Extends f (fixed ∩ f.scope) env := by
  constructor
  · rintro ⟨x, agrees, holds⟩
    exact ⟨x, fun v hv => agrees v (mem_inter.mp hv).1, holds⟩
  · rintro ⟨x, agrees, holds⟩
    let w := fun v => if v ∈ f.scope then x v else env v
    refine ⟨w, ?_, f.preserve_true x w ?_ holds⟩
    · intro v hv
      by_cases mentioned : v ∈ f.scope
      · simpa [w, mentioned] using agrees v (mem_inter.mpr ⟨hv, mentioned⟩)
      · simp [w, mentioned]
    · intro v p h
      have mentioned : v ∈ f.scope := mem_image.mpr ⟨(v, p), h.1, rfl⟩
      simpa [w, mentioned] using h.2

omit [DecidableEq I] in
theorem extends_congr (f : NNF I) (fixed : Finset I) {a b : I → Bool}
    (same : Agree fixed a b) : Extends f fixed a ↔ Extends f fixed b := by
  constructor
  · rintro ⟨x, hx, holds⟩
    exact ⟨x, fun i hi => (hx i hi).trans (same i hi), holds⟩
  · rintro ⟨x, hx, holds⟩
    exact ⟨x, fun i hi => (hx i hi).trans (same i hi).symm, holds⟩

/-- Preserve every true signed occurrence of both witnesses outside the fixed boundary. -/
theorem glue (l r : NNF I) (fixed : Finset I) (env x y : I → Bool)
    (xFixed : Agree fixed x env) (yFixed : Agree fixed y env)
    (shared : Agree (clashes l r) x y) :
    ∃ w, Agree fixed w env ∧
      (∀ v p, Demands l x v p → w v = p) ∧ (∀ v p, Demands r y v p → w v = p) := by
  classical
  let positive := fun v => Demands l x v true ∨ Demands r y v true
  let w := fun v => if v ∈ fixed then env v else if positive v then true else false
  have compatible : ∀ v, Demands l x v false ∨ Demands r y v false → ¬ positive v := by
    intro v negative pos
    rcases negative with leftFalse | rightFalse <;> rcases pos with leftTrue | rightTrue
    · have impossible := leftFalse.2.symm.trans leftTrue.2
      contradiction
    · have agree := shared v (mem_clashes.mpr ⟨false, leftFalse.1, rightTrue.1⟩)
      have impossible := leftFalse.2.symm.trans (agree.trans rightTrue.2)
      contradiction
    · have agree := shared v (mem_clashes.mpr ⟨true, leftTrue.1, rightFalse.1⟩)
      have impossible := leftTrue.2.symm.trans (agree.trans rightFalse.2)
      contradiction
    · have impossible := rightFalse.2.symm.trans rightTrue.2
      contradiction
  have preserves : ∀ v p, Demands l x v p ∨ Demands r y v p → w v = p := by
    intro v p needed
    by_cases retained : v ∈ fixed
    · rcases needed with left | right
      · simpa [w, retained] using (xFixed v retained).symm.trans left.2
      · simpa [w, retained] using (yFixed v retained).symm.trans right.2
    · cases p
      · simp [w, retained, compatible v needed]
      · simp [w, retained, show positive v from needed]
  exact ⟨w, fun v hv => by simp [w, hv], fun v p h => preserves v p (Or.inl h),
    fun v p h => preserves v p (Or.inr h)⟩

theorem extends_and (l r : NNF I) (fixed : Finset I) (env : I → Bool) :
    Extends (.and l r) fixed env ↔
      ∃ a, Agree fixed a env ∧
        Extends l (fixed ∪ clashes l r) a ∧ Extends r (fixed ∪ clashes l r) a := by
  constructor
  · rintro ⟨x, agrees, holds⟩
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp holds
    exact ⟨x, agrees, ⟨x, fun _ _ => rfl, left⟩, ⟨x, fun _ _ => rfl, right⟩⟩
  · rintro ⟨a, aFixed, ⟨x, xAgrees, left⟩, ⟨y, yAgrees, right⟩⟩
    obtain ⟨w, wFixed, wLeft, wRight⟩ := glue l r fixed env x y
      (fun v hv => (xAgrees v (mem_union_left _ hv)).trans (aFixed v hv))
      (fun v hv => (yAgrees v (mem_union_left _ hv)).trans (aFixed v hv))
      (fun v hv => (xAgrees v (mem_union_right _ hv)).trans
        (yAgrees v (mem_union_right _ hv)).symm)
    exact ⟨w, wFixed, Bool.and_eq_true_iff.mpr
      ⟨l.preserve_true x w wLeft left, r.preserve_true y w wRight right⟩⟩

omit [DecidableEq I] in
theorem extends_or (l r : NNF I) (fixed : Finset I) (env : I → Bool) :
    Extends (.or l r) fixed env ↔ Extends l fixed env ∨ Extends r fixed env := by
  constructor
  · rintro ⟨x, agrees, holds⟩
    rcases Bool.or_eq_true_iff.mp holds with left | right
    · exact Or.inl ⟨x, agrees, left⟩
    · exact Or.inr ⟨x, agrees, right⟩
  · rintro (⟨x, agrees, left⟩ | ⟨x, agrees, right⟩)
    · exact ⟨x, agrees, Bool.or_eq_true_iff.mpr (Or.inl left)⟩
    · exact ⟨x, agrees, Bool.or_eq_true_iff.mpr (Or.inr right)⟩

def freshClashes (l r : NNF I) (fixed : Finset I) : Finset I := clashes l r \ fixed

def writeBits (env : I → Bool) (fresh ones : Finset I) : I → Bool :=
  fun v => if v ∈ fresh then decide (v ∈ ones) else env v

theorem extends_and_finset (l r : NNF I) (fixed : Finset I) (env : I → Bool) :
    Extends (.and l r) fixed env ↔
      ∃ ones ∈ (freshClashes l r fixed).powerset,
        Extends l (fixed ∪ clashes l r) (writeBits env (freshClashes l r fixed) ones) ∧
        Extends r (fixed ∪ clashes l r) (writeBits env (freshClashes l r fixed) ones) := by
  let fresh := freshClashes l r fixed
  rw [extends_and]
  constructor
  · rintro ⟨a, aFixed, left, right⟩
    let ones := fresh.filter fun v => a v = true
    have same : Agree (fixed ∪ clashes l r) a (writeBits env fresh ones) := by
      intro v hv
      by_cases newly : v ∈ fresh
      · simp [writeBits, newly, ones]
      · have retained : v ∈ fixed := by
          rcases mem_union.mp hv with h | h
          · exact h
          · by_contra nonfixed
            exact newly (mem_sdiff.mpr ⟨h, nonfixed⟩)
        simpa [writeBits, newly] using aFixed v retained
    exact ⟨ones, mem_powerset.mpr (filter_subset _ _),
      (extends_congr l _ same).mp left, (extends_congr r _ same).mp right⟩
  · rintro ⟨ones, _, left, right⟩
    refine ⟨writeBits env fresh ones, ?_, left, right⟩
    intro v hv
    have notNew : v ∉ fresh := fun member => (mem_sdiff.mp member).2 hv
    simp [writeBits, notNew]

theorem number_of_branches (l r : NNF I) (fixed : Finset I) :
    ((freshClashes l r fixed).powerset).card = 2 ^ (freshClashes l r fixed).card :=
  card_powerset _

end PolarityProjection

#print axioms PolarityProjection.glue
#print axioms PolarityProjection.extends_restrict
#print axioms PolarityProjection.extends_and_finset
