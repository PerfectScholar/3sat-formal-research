import ResidualScopeClauseHullGeometry

/-! Decide from the two source clauses whether their conjunction has an exact first-moment read. -/
namespace CanonicalResidual.PinSummary.ClauseHull

open Cslib.Logic.PL
open Partial (HasHit)

def raw {I : Type} : Features (I → Bool) I := liftBits fun a i => a i

private theorem sameBit (a b : Bool) : encodeBit a = encodeBit b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem raw_injective {I : Type} : Function.Injective (@raw I) :=
  fun a b eq => funext fun i => (sameBit (a i) (b i)).mp (congrFun eq i)

theorem raw_surjective {I : Type} : Function.Surjective (@raw I) := by
  intro x
  refine ⟨fun i => decide (x i = 1),funext fun i => ?_⟩
  have two : ∀ v : Field, v = 0 ∨ v = 1 := by decide
  change encodeBit (decide (x i = 1)) = x i
  rcases two (x i) with zero | one
  · rw [zero]
    decide
  · rw [one]
    decide

theorem raw_read_iff_span {I : Type} (query : Set (I → Bool)) :
    (∃ read : AffineSubspace Field (Bits I) → Prop, ∀ rows,
      read (summary raw rows) ↔ HasHit rows query) ↔
      (↑(summary raw queryᶜ) : Set (Bits I)) = raw '' queryᶜ := by
  classical
  rw [Partial.decode_query_iff]
  constructor
  · intro separate
    apply Set.Subset.antisymm
    · intro x inside
      obtain ⟨a,rfl⟩ := raw_surjective x
      exact ⟨a,fun yes => separate a yes inside,rfl⟩
    · exact subset_affineSpan Field _
  · intro eq a yes inside
    have hit := Eq.mp (congrArg (fun s : Set (Bits I) => raw a ∈ s) eq) inside
    obtain ⟨b,no,same⟩ := hit
    exact no (raw_injective same ▸ yes)

def bad {I : Type} (r : Clause I) : Set (I → Bool) := {a | r.eval a = false}

theorem bad_iff {I : Type} (r : Clause I) (a : I → Bool) :
    a ∈ bad r ↔ ∀ l ∈ r, a l.1 = !l.2 := by
  have falsity : r.eval a = false ↔ ¬ r.eval a = true := by cases r.eval a <;> decide
  have opposite : ∀ x y : Bool, (x ≠ y) ↔ x = !y := by decide
  change r.eval a = false ↔ _
  rw [falsity,Clause.eval_eq_true_iff]
  push Not
  simp only [opposite]

def taut {I : Type} [DecidableEq I] (r : Clause I) : Bool :=
  r.any (fun l => r.contains (l.1,!l.2))

theorem taut_bad_empty {I : Type} [DecidableEq I] {r : Clause I} (exam : taut r = true) :
    bad r = ∅ := by
  obtain ⟨l,seen,flip⟩ := List.any_eq_true.mp exam
  have used : (l.1,!l.2) ∈ r := List.contains_iff_mem.mp flip
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a badRow
  have holds := (bad_iff r a).mp badRow
  have p := holds l seen
  have q : a l.1 = !(!l.2) := holds _ used
  have distinct : ∀ b : Bool, (!b) ≠ !(!b) := by decide
  exact distinct _ (p.symm.trans q)

private theorem agree_sign {I : Type} [DecidableEq I] {r : Clause I} (exam : taut r = false)
    {l p : Literal I} (seen : l ∈ r) (used : p ∈ r) (same : l.1 = p.1) : l.2 = p.2 := by
  by_contra differ
  have opposite : ∀ x y : Bool, x ≠ y → y = !x := by decide
  have eq : p = (l.1,!l.2) := Prod.ext same.symm (opposite _ _ differ)
  have yes : taut r = true := List.any_eq_true.mpr ⟨l,seen,List.contains_iff_mem.mpr (eq ▸ used)⟩
  rw [exam] at yes
  contradiction

def names {I : Type} [DecidableEq I] (r : Clause I) : Finset I := (r.map Prod.fst).toFinset

theorem mem_names {I : Type} [DecidableEq I] {r : Clause I} {i : I} :
    i ∈ names r ↔ ∃ l ∈ r, l.1 = i := by
  simp only [names,List.mem_toFinset,List.mem_map]

def base {I : Type} [DecidableEq I] (r : Clause I) (i : I) : Bool :=
  match r.find? (fun l => decide (l.1 = i)) with
  | none => false
  | some l => !l.2

theorem base_at_lit {I : Type} [DecidableEq I] {r : Clause I} (exam : taut r = false)
    {l : Literal I} (used : l ∈ r) : base r l.1 = !l.2 := by
  unfold base
  cases h : r.find? (fun p => decide (p.1 = l.1)) with
  | none =>
    have no := (List.find?_eq_none.mp h) l used
    simp at no
  | some p =>
    have same : p.1 = l.1 := of_decide_eq_true
      (List.find?_some (p := fun p : Literal I => decide (p.1 = l.1)) h)
    have sign := agree_sign exam (List.mem_of_find?_eq_some h) used same
    simp [sign]

theorem raw_bad_iff_cube {I : Type} [DecidableEq I] {r : Clause I} (exam : taut r = false) (a : I → Bool) :
    a ∈ bad r ↔ raw a ∈ cube (names r) (raw (base r)) := by
  rw [bad_iff,mem_cube]
  constructor
  · intro avoid i marked
    obtain ⟨l,seen,rfl⟩ := mem_names.mp marked
    exact (sameBit _ _).mpr ((avoid l seen).trans (base_at_lit exam seen).symm)
  · intro model l used
    have same := (sameBit _ _).mp (model _ (mem_names.mpr ⟨l,used,rfl⟩))
    exact same.trans (base_at_lit exam used)

theorem raw_image_bad {I : Type} [DecidableEq I] {r : Clause I} (exam : taut r = false) :
    raw '' bad r = (↑(cube (names r) (raw (base r))) : Set (Bits I)) := by
  ext x
  obtain ⟨a,rfl⟩ := raw_surjective x
  constructor
  · rintro ⟨b,avoid,eq⟩
    exact (raw_bad_iff_cube exam a).mp (raw_injective eq ▸ avoid)
  · intro yes
    exact ⟨a,(raw_bad_iff_cube exam a).mpr yes,rfl⟩

theorem cube_le_lits {I : Type} [DecidableEq I] {r s : Clause I}
    (hr : taut r = false) (hs : taut s = false) :
    cube (names r) (raw (base r)) ≤ cube (names s) (raw (base s)) ↔ s ⊆ r := by
  rw [cube_le_iff]
  constructor
  · intro relation l used
    obtain ⟨names_,bits⟩ := relation l.1 (mem_names.mpr ⟨l,used,rfl⟩)
    obtain ⟨p,seen,same⟩ := mem_names.mp names_
    have values : base r l.1 = base s l.1 := (sameBit _ _).mp bits
    rw [← same,base_at_lit hr seen,same,base_at_lit hs used] at values
    have compare : ∀ x y : Bool, (!x) = !y → x = y := by decide
    exact (Prod.ext same (compare _ _ values) : p = l) ▸ seen
  · intro included i used
    obtain ⟨l,seen,rfl⟩ := mem_names.mp used
    have there := included seen
    exact ⟨mem_names.mpr ⟨l,there,rfl⟩,(sameBit _ _).mpr
      ((base_at_lit hr there).trans (base_at_lit hs seen).symm)⟩

def hasName {I : Type} [DecidableEq I] (r : Clause I) (i : I) : Bool :=
  r.any (fun l => decide (l.1 = i))

def subNames {I : Type} [DecidableEq I] (r s : Clause I) : Bool :=
  r.all (fun l => hasName s l.1)

theorem subNames_exact {I : Type} [DecidableEq I] (r s : Clause I) :
    subNames r s = true ↔ names r ⊆ names s := by
  have has (i : I) : hasName s i = true ↔ i ∈ names s := by
    simp [hasName, List.any_eq_true, mem_names]
  change (r.all fun l => hasName s l.1) = true ↔ _
  rw [List.all_eq_true]
  simp only [has]
  exact ⟨fun h _ used => let ⟨l,seen,eq⟩ := mem_names.mp used; eq ▸ h l seen,
    fun h l seen => h (mem_names.mpr ⟨l,seen,rfl⟩)⟩

def subLits {I : Type} [DecidableEq I] (r s : Clause I) : Bool :=
  r.all s.contains

theorem subLits_exact {I : Type} [DecidableEq I] (r s : Clause I) :
    subLits r s = true ↔ r ⊆ s := by
  rw [subLits,List.all_eq_true]
  exact ⟨fun h _ used => List.contains_iff_mem.mp (h _ used),
    fun h _ used => List.contains_iff_mem.mpr (h used)⟩

def collapse {I : Type} [DecidableEq I] (r s : Clause I) : Bool :=
  taut r || taut s || (subNames r s && subNames s r) || subLits r s || subLits s r

def pairQuery {I : Type} (r s : Clause I) : Set (I → Bool) :=
  {a | r.eval a = true ∧ s.eval a = true}

theorem pair_complement {I : Type} (r s : Clause I) : (pairQuery r s)ᶜ = bad r ∪ bad s := by
  ext a
  change (¬ (r.eval a = true ∧ s.eval a = true)) ↔ r.eval a = false ∨ s.eval a = false
  cases r.eval a <;> cases s.eval a <;> decide

theorem collapse_span_iff {I : Type} [DecidableEq I] (r s : Clause I) :
    collapse r s = true ↔
      (↑(summary raw (pairQuery r s)ᶜ) : Set (Bits I)) = raw '' (pairQuery r s)ᶜ := by
  unfold summary
  rw [pair_complement,Set.image_union]
  cases hr : taut r <;> cases hs : taut s
  · rw [raw_image_bad hr,raw_image_bad hs,← failing,union_span_exact_iff,cube_le_lits hr hs,cube_le_lits hs hr]
    simp only [collapse,hr,hs,Bool.or_false,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
      subNames_exact,subLits_exact]
    have same : (names r ⊆ names s ∧ names s ⊆ names r) ↔ names r = names s :=
      ⟨fun h => Finset.Subset.antisymm h.1 h.2,fun h => by simp [h]⟩
    rw [same]
    tauto
  · rw [raw_image_bad hr,taut_bad_empty hs,Set.image_empty,Set.union_empty,AffineSubspace.affineSpan_coe]
    simp [collapse,hs]
  · rw [raw_image_bad hs,taut_bad_empty hr,Set.image_empty,Set.empty_union,AffineSubspace.affineSpan_coe]
    simp [collapse,hr]
  · rw [taut_bad_empty hr,taut_bad_empty hs,Set.image_empty,Set.union_empty,AffineSubspace.span_empty]
    simp [collapse,hr]

theorem collapse_exact {I : Type} [DecidableEq I] (r s : Clause I) :
    collapse r s = true ↔
      ∃ read : AffineSubspace Field (Bits I) → Prop, ∀ rows,
        read (summary raw rows) ↔ HasHit rows (pairQuery r s) :=
  (collapse_span_iff r s).trans (raw_read_iff_span _).symm

theorem collapse_read_points {I : Type} [DecidableEq I] {r s : Clause I}
    (recognized : collapse r s = true) (rows : Set (I → Bool)) :
    (∃ a ∈ pairQuery r s, raw a ∈ summary raw rows) ↔ HasHit rows (pairQuery r s) := by
  classical
  constructor
  · rintro ⟨a,yes,inside⟩
    by_contra no
    have incl : rows ⊆ (pairQuery r s)ᶜ := fun b hb agrees => no ⟨b,hb,agrees⟩
    have wrong : raw a ∈ summary raw (pairQuery r s)ᶜ :=
      affineSpan_mono Field (Set.image_mono incl) inside
    have hit := Eq.mp (congrArg (fun s : Set (Bits I) => raw a ∈ s)
      ((collapse_span_iff r s).mp recognized)) wrong
    obtain ⟨b,miss,eq⟩ := hit
    exact miss (raw_injective eq ▸ yes)
  · rintro ⟨a,ha,yes⟩
    exact ⟨a,yes,subset_affineSpan Field _ ⟨a,ha,rfl⟩⟩

theorem same_summary_same_answer {I : Type} [DecidableEq I] {r s : Clause I}
    (recognized : collapse r s = true) {rows generators : Set (I → Bool)}
    (exactHull : summary raw rows = summary raw generators) :
    HasHit generators (pairQuery r s) ↔ HasHit rows (pairQuery r s) := by
  obtain ⟨read,correct⟩ := (collapse_exact r s).mp recognized
  rw [← correct rows,← correct generators,exactHull]

theorem open_collision {I : Type} [DecidableEq I] {r s : Clause I}
    (open_ : collapse r s = false) :
    ∃ a ∈ pairQuery r s,
      summary raw (insert a (pairQuery r s)ᶜ) = summary raw (pairQuery r s)ᶜ := by
  classical
  have no : ¬ ∀ a ∈ pairQuery r s, raw a ∉ summary raw (pairQuery r s)ᶜ := by
    intro proposed
    have closed := (collapse_exact r s).mpr ((Partial.decode_query_iff raw _).mpr proposed)
    rw [open_] at closed
    contradiction
  push Not at no
  obtain ⟨a,yes,hull⟩ := no
  exact ⟨a,yes,(Partial.insert_summary_eq_iff raw _ _).mpr hull⟩

end CanonicalResidual.PinSummary.ClauseHull
