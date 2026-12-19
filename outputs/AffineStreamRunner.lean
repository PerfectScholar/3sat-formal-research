import AffineStream

/-! The streaming recurrence, instantiated on an arbitrary affine formula.
    This is a semantic reference with finite-dimensional linear maps. -/

namespace AffineStreamRunner

open AffinePivotDefect AffineScopeJoin AffineUnionProjection
  AffineRelationContraction AffineVolumeSAT AffineWeightedProjection AffineStream
open scoped BigOperators

variable {V : Type} [AddCommGroup V] [Module F₂ V]

def clauseScope (c : Clause V) : Submodule F₂ V :=
  Submodule.span F₂ {row | ∃ lit ∈ c, lit.1 = row}

def scope : ClauseSet V → Submodule F₂ V
  | [] => ⊥
  | c :: rest => clauseScope c ⊔ scope rest

def localize (c : Clause V) (rest : ClauseSet V) : Clause (scope (c :: rest)) :=
  c.attach.map fun l => (⟨l.val.1, Submodule.mem_sup_left
    (Submodule.subset_span ⟨l.val, l.property, rfl⟩ : l.val.1 ∈ clauseScope c)⟩, l.val.2)

theorem rejects_localize (c : Clause V) (rest : ClauseSet V) (f : Witness V) :
    Rejects (localize c rest) (f.comp (scope (c :: rest)).subtype) ↔ Rejects c f := by
  constructor
  · intro rejects lit hl
    have source : lit ∈ c := hl
    let tagged : {l // l ∈ c} := ⟨lit, source⟩
    let localized : scope (c :: rest) × F₂ :=
      ⟨⟨lit.1, Submodule.mem_sup_left (Submodule.subset_span ⟨lit, hl, rfl⟩ :
        lit.1 ∈ clauseScope c)⟩, lit.2⟩
    have member : localized ∈ localize c rest :=
      List.mem_map.mpr ⟨tagged, by simp, rfl⟩
    exact rejects localized member
  · intro rejects lit hl
    obtain ⟨original, _, rfl⟩ := List.mem_map.mp hl
    exact rejects original.val original.property

noncomputable def consume (c : Clause V) (pieces : Terms (Witness V)) : Terms (Witness V) := by
  classical
  exact if h : ∃ p : Flat (Witness V), ∀ f, p.Has f ↔ Rejects c f then
    exclude (Classical.choose h) pieces else pieces

open Classical in
theorem consume_exact (c : Clause V) (pieces : Terms (Witness V)) (x : Witness V) :
    value (consume c pieces) x = if Rejects c x then 0 else value pieces x := by
  classical
  unfold consume
  split
  · rename_i existsFlat
    rw [exclude_exact, Classical.choose_spec existsFlat x]
  · rename_i impossible
    have no := (clause_rejects_flat c).resolve_right impossible
    exact (ite_eq_right (fun h => no ⟨x, h⟩)).symm

def forgetNext (c : Clause V) (rest : ClauseSet V) :
    Section (scope (c :: rest)) →ₗ[F₂] Section (scope rest) :=
  restriction le_sup_right

def observe (formula : ClauseSet V) : Witness V →ₗ[F₂] Section (scope formula) :=
  (scope formula).subtype.dualMap

theorem observe_next (c : Clause V) (formula : ClauseSet V) :
    (forgetNext c formula).comp (observe (c :: formula)) = observe formula := by
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro x
  rfl

noncomputable def run : (formula : ClauseSet V) → Terms (Section (scope formula)) → ℤ
  | [], pieces => value pieces 0
  | c :: rest, pieces =>
    run rest (project (forgetNext c rest) (consume (localize c rest) pieces))

theorem satisfies_cons (c : Clause V) (rest : ClauseSet V) (f : Witness V) :
    Satisfied (c :: rest) f ↔ ¬ Rejects c f ∧ Satisfied rest f := by
  classical
  constructor
  · intro yes
    refine ⟨?_, fun e he => yes e (List.mem_cons_of_mem _ he)⟩
    intro no
    obtain ⟨lit, hl, hits⟩ := yes c List.mem_cons_self
    exact no lit hl hits
  · rintro ⟨accepted, tail⟩ e he
    rcases List.mem_cons.mp he with rfl | later
    · by_contra! no
      exact accepted no
    · exact tail e later

open Classical in
theorem run_correct [FiniteDimensional F₂ V] [Fintype (Witness V)]
    (formula : ClauseSet V) (pieces : Terms (Section (scope formula))) (weights : Witness V → ℤ)
    (invariant : ∀ x, value pieces x = marginal (observe formula) weights x) :
    run formula pieces = ∑ x : Witness V, if Satisfied formula x then weights x else 0 := by
  classical
  induction formula generalizing weights with
  | nil =>
      change value pieces 0 = _
      rw [invariant, marginal]
      apply Finset.sum_congr rfl
      intro x _
      have zero : observe [] x = 0 := by
        apply LinearMap.ext
        intro row
        have valueZero := (Submodule.mem_bot (R := F₂)).mp row.property
        change x row.val = 0
        rw [valueZero, map_zero]
      simp [zero, Satisfied]
  | cons c rest ih =>
      let active := scope (c :: rest)
      have finite : Finite (Section active) :=
        Nat.finite_of_card_ne_zero (by rw [AffineBoundaryTree.signature_count]; positivity)
      let _ := Fintype.ofFinite (Section active)
      let projected := project (forgetNext c rest) (consume (localize c rest) pieces)
      let revised : Witness V → ℤ := fun f => if Rejects c f then 0 else weights f
      have nextInvariant (x : Section (scope rest)) :
          value projected x = marginal (observe rest) revised x := by
        have update (y : Section active) :
            value (consume (localize c rest) pieces) y =
              marginal (observe (c :: rest)) revised y := by
          rw [consume_exact, invariant]
          have pushMask := marginal_condition (observe (c :: rest))
            (Rejects (localize c rest)) weights y
          exact pushMask.symm.trans (by
            apply congrArg (fun weight => marginal (observe (c :: rest)) weight y)
            funext f
            rw [show Rejects (localize c rest) (observe (c :: rest) f) ↔ Rejects c f from
              rejects_localize c rest f])
        change value (project (forgetNext c rest) (consume (localize c rest) pieces)) x = _
        rw [project_exact, show value (consume (localize c rest) pieces) =
          marginal (observe (c :: rest)) revised from funext update, marginal_comp, observe_next]
      change run rest projected = _
      rw [ih projected revised nextInvariant]
      apply Finset.sum_congr rfl
      intro x _
      rw [satisfies_cons]
      by_cases bad : Rejects c x <;> by_cases yes : Satisfied rest x <;> simp [revised, bad, yes]

noncomputable def initial (formula : ClauseSet V) : Terms (Section (scope formula)) :=
  project (observe formula) [(⟨0, ⊤⟩, 1)]

open Classical in
theorem model_count [FiniteDimensional F₂ V] [Fintype (Witness V)] (formula : ClauseSet V) :
    run formula (initial formula) = ∑ x : Witness V, if Satisfied formula x then 1 else 0 := by
  apply run_correct formula _ (fun _ => 1)
  intro x
  rw [initial, project_exact]
  congr 1
  funext f
  simp [value, Flat.Has]

end AffineStreamRunner

#print axioms AffineStreamRunner.rejects_localize
#print axioms AffineStreamRunner.run_correct
#print axioms AffineStreamRunner.model_count
