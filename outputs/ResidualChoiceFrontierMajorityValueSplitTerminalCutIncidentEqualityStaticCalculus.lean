import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityRelayExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Static

open SignedSharing (Form Triple Source rowHolds complement_source)
open Ports.Closure (tautology)

inductive Fact where
  | equal (p x : Nat)
  | marked (p trial x : Nat)

inductive Derives (f : Form) : Fact → Prop where
  | reflexive (p : Nat) : Derives f (.equal p p)
  | symmetric {p x : Nat} : Derives f (.equal p x) → Derives f (.equal x p)
  | transitive {p x y : Nat} : Derives f (.equal p x) → Derives f (.equal x y) → Derives f (.equal p y)
  | seed (p t : Nat) : Derives f (.marked p t t)
  | inherit {p t x y : Nat} :
      Derives f (.equal x y) → Derives f (.marked p t x) → Derives f (.marked p t y)
  | pinClash {p t x : Nat} :
      Derives f (.equal p x) → Derives f (.marked p t x) → Derives f (.equal p t)
  | forceRight {p t x y z : Nat} : (x,y,z) ∈ f →
      Derives f (.equal p y) → Derives f (.marked p t x) → Derives f (.marked p t z)
  | forceLeft {p t x y z : Nat} : (x,y,z) ∈ f →
      Derives f (.equal p z) → Derives f (.marked p t x) → Derives f (.marked p t y)
  | rowClash {p t x y z : Nat} : (x,y,z) ∈ f →
      Derives f (.equal p x) → Derives f (.marked p t y) → Derives f (.marked p t z) → Derives f (.equal p t)

def Meaning (a : Nat → Bool) : Fact → Prop
  | .equal p x => a p = a x
  | .marked p t x => a p = false → a t = true → a x = true

private theorem truth_follows {x y z : Bool} (row : x = y ∨ x = z) (no : y = false) (yes : x = true) :
    z = true := by
  rw [yes,no] at row
  exact (row.resolve_left (by decide : true ≠ false)).symm

private theorem row_conflict {x y z : Bool} (row : x = y ∨ x = z)
    (one : x = false) (two : y = true) (three : z = true) : False := by
  rw [one,two,three] at row
  exact row.elim Bool.false_ne_true Bool.false_ne_true

private theorem equality_from_trials {f : Form} {p t : Nat}
    (check : ∀ a, Source f a → a p = false → a t = true → False)
    (a : Nat → Bool) (model : Source f a) : a p = a t := by
  cases ap : a p <;> cases atT : a t
  · rfl
  · exact (check a model ap atT).elim
  · exact (check (fun y => !(a y)) (complement_source model) (by simp [ap]) (by simp [atT])).elim
  · rfl

theorem Derives.sound {f : Form} {fact : Fact} (proof : Derives f fact)
    (a : Nat → Bool) (model : Source f a) : Meaning a fact := by
  induction proof generalizing a with
  | reflexive => rfl
  | symmetric _ ih => exact (ih a model).symm
  | transitive _ _ h₁ h₂ => exact (h₁ a model).trans (h₂ a model)
  | seed => exact fun _ yes => yes
  | inherit _ _ known mark =>
    intro pFalse tTrue
    exact (known a model).symm.trans (mark a model pFalse tTrue)
  | pinClash _ _ known mark =>
    apply equality_from_trials (a := a) (model := model)
    intro b valid pFalse tTrue
    exact Bool.noConfusion ((pFalse.symm.trans (known b valid)).trans (mark b valid pFalse tTrue))
  | forceRight row _ _ known mark =>
    intro pFalse tTrue
    exact truth_follows (model _ row) ((known a model).symm.trans pFalse) (mark a model pFalse tTrue)
  | forceLeft row _ _ known mark =>
    intro pFalse tTrue
    exact truth_follows ((model _ row).elim Or.inr Or.inl)
      ((known a model).symm.trans pFalse) (mark a model pFalse tTrue)
  | rowClash row _ _ _ known left right =>
    apply equality_from_trials (a := a) (model := model)
    intro b valid pFalse tTrue
    exact row_conflict (valid _ row) ((known b valid).symm.trans pFalse)
      (left b valid pFalse tTrue) (right b valid pFalse tTrue)

def ProjectedMeaning (out : Query) (ρ : Nat → Nat) : Fact → Prop
  | .equal p x => ρ p = ρ x
  | .marked p t x => ∀ a, Source (Pivot.incident out.1 (ρ p)) a →
      a (ρ p) = false → a (ρ t) = true → a (ρ x) = true

private theorem belongs_to_star {q out : Query} {ρ : Nat → Nat} {p : Nat} {r : Triple}
    (view : Projection q out ρ) (used : r ∈ q.1) (mentions : Pivot.mentions (Pivot.rename ρ r) (ρ p) = true)
    {a : Nat → Bool} (valid : Source (Pivot.incident out.1 (ρ p)) a) : rowHolds r (a ∘ ρ) := by
  change rowHolds (Pivot.rename ρ r) a
  cases trivial : tautology (Pivot.rename ρ r) with
  | false => exact valid _ (List.mem_filter.mpr ⟨view.keeps_row used trivial,mentions⟩)
  | true => exact ((tautology_exact ..).mp trivial).imp (congrArg a) (congrArg a)

private theorem projection_equality {out : Query} {p t : Nat} (fix : IncidentEquality.select out = none)
    (clash : ∀ a, Source (Pivot.incident out.1 p) a → a p = false → a t = true → False) :
    p = t := by
  apply fixed_recognizes_equal (p := p) (x := t) fix
  apply (recognizes_fixed ..).mpr
  intro a works pFalse
  exact Bool.eq_false_iff.mpr (clash a works pFalse)

theorem Derives.projected {q out : Query} {ρ : Nat → Nat} (view : Projection q out ρ)
    (fix : IncidentEquality.select out = none) {fact : Fact} (proof : Derives q.1 fact) :
    ProjectedMeaning out ρ fact := by
  induction proof with
  | reflexive => rfl
  | symmetric _ ih => exact ih.symm
  | transitive _ _ h₁ h₂ => exact h₁.trans h₂
  | seed => exact fun _ _ _ yes => yes
  | inherit _ _ known mark =>
    intro a valid pFalse tTrue
    rw [← known]
    exact mark a valid pFalse tTrue
  | pinClash _ _ known mark =>
    apply projection_equality fix
    intro a valid pFalse tTrue
    exact Bool.noConfusion ((pFalse.symm.trans (congrArg a known)).trans (mark a valid pFalse tTrue))
  | forceRight row _ _ known mark =>
    intro a valid pFalse tTrue
    have work := belongs_to_star view row
      ((Pivot.mentions_exact ..).mpr (Or.inr (Or.inl (Eq.symm known)))) valid
    exact truth_follows work ((congrArg a known).symm.trans pFalse) (mark a valid pFalse tTrue)
  | forceLeft row _ _ known mark =>
    intro a valid pFalse tTrue
    have work := belongs_to_star view row
      ((Pivot.mentions_exact ..).mpr (Or.inr (Or.inr (Eq.symm known)))) valid
    exact truth_follows (work.elim Or.inr Or.inl) ((congrArg a known).symm.trans pFalse)
      (mark a valid pFalse tTrue)
  | rowClash row _ _ _ known left right =>
    apply projection_equality fix
    intro a valid pFalse tTrue
    have work := belongs_to_star view row
      ((Pivot.mentions_exact ..).mpr (Or.inl (Eq.symm known))) valid
    exact row_conflict work ((congrArg a known).symm.trans pFalse)
      (left a valid pFalse tTrue) (right a valid pFalse tTrue)

theorem Derives.neighborhood_witness {f : Form} {p t : Nat} (outside : ¬ Derives f (.equal p t)) :
    ∃ a : Nat → Bool,
      a p = false ∧ a t = true ∧
      (∀ x y,Derives f (.equal x y) → a x = a y) ∧
      ∀ x y z,(x,y,z) ∈ f →
        (Derives f (.equal p x) ∨ Derives f (.equal p y) ∨ Derives f (.equal p z)) →
        rowHolds (x,y,z) a := by
  classical
  let a (x : Nat) := Decidable.decide (Derives f (.marked p t x))
  have pFalse : a p = false := decide_eq_false (fun h => outside (.pinClash (.reflexive p) h))
  have tTrue : a t = true := decide_eq_true (.seed p t)
  have invariant (x y : Nat) (h : Derives f (.equal x y)) : a x = a y := by
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun one => decide_eq_true (.inherit h (of_decide_eq_true one)),
      fun two => decide_eq_true (.inherit h.symmetric (of_decide_eq_true two))⟩
  refine ⟨a,pFalse,tTrue,invariant,?_⟩
  intro x y z listed scope
  rcases scope with center | left | right
  · have xFalse : a x = false := (invariant p x center).symm.trans pFalse
    by_cases yTrue : a y = true
    · have zFalse : a z = false := Bool.eq_false_iff.mpr (fun zTrue =>
        outside (.rowClash listed center (of_decide_eq_true yTrue) (of_decide_eq_true zTrue)))
      exact Or.inr (xFalse.trans zFalse.symm)
    · exact Or.inl (xFalse.trans (Bool.eq_false_iff.mpr yTrue).symm)
  · have yFalse : a y = false := (invariant p y left).symm.trans pFalse
    by_cases xTrue : a x = true
    · have zTrue : a z = true := decide_eq_true (.forceRight listed left (of_decide_eq_true xTrue))
      exact Or.inr (xTrue.trans zTrue.symm)
    · exact Or.inl ((Bool.eq_false_iff.mpr xTrue).trans yFalse.symm)
  · have zFalse : a z = false := (invariant p z right).symm.trans pFalse
    by_cases xTrue : a x = true
    · have yTrue : a y = true := decide_eq_true (.forceLeft listed right (of_decide_eq_true xTrue))
      exact Or.inl (xTrue.trans yTrue.symm)
    · exact Or.inr ((Bool.eq_false_iff.mpr xTrue).trans zFalse.symm)

theorem Derives.unit_from_equal_ends {f : Form} {x y z : Nat} (listed : (x,y,z) ∈ f)
    (related : Derives f (.equal y z)) : Derives f (.equal x y) := by
  have mark : Derives f (.marked y x z) := .forceRight listed (.reflexive y) (.seed y x)
  exact (.pinClash related mark : Derives f (.equal y x)).symmetric

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Static
