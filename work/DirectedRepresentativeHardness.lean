import ResidualBijectionBarrier

/-! For an arbitrary 3-CNF F, construct two satisfiable residuals of a
    single selector. One residual covers both in every external context
    exactly when F is unsatisfiable. The construction adds two clauses per
    input clause and five fixed clauses. -/

namespace DirectedRepresentativeHardness

open Cslib.Logic.PL ResidualThresholdCNF

inductive Flag
  | left
  | right
  | pass

abbrev Variable {V : Type} (f : CNF V) := Flag ⊕ (V ⊕ Fin f.length)

def flag {V : Type} {f : CNF V} (g : Flag) : Variable f := .inl g
def rawVar {V : Type} {f : CNF V} (v : V) : Variable f := .inr (.inl v)
def auxVar {V : Type} {f : CNF V} (i : Fin f.length) : Variable f := .inr (.inr i)

def pair {V : Type} (f : CNF V) (i : Fin f.length) : CNF (Variable f) :=
  [((flag .pass, true) :: Clause.relabel rawVar (f.get i |>.take 1)) ++ [(auxVar i, true)],
    (auxVar i, false) :: Clause.relabel rawVar (f.get i |>.drop 1)]

def common {V : Type} (f : CNF V) : CNF (Variable f) :=
  orGate (flag .pass) (flag .left, false) (flag .right, true) ++
    (List.finRange f.length).flatMap (pair f)

def chosen (s : Bool) : Flag := if s then .right else .left

def residual {V : Type} (f : CNF V) (s : Bool) : CNF (Variable f) :=
  common f ++ [[(flag (chosen s), true)]]

def formula {V : Type} (f : CNF V) : CNF (Fin 1 ⊕ Variable f) :=
  (common f).relabel Sum.inr ++
    [[(.inl 0, true), (.inr (flag .left), true)],
     [(.inl 0, false), (.inr (flag .right), true)]]

theorem restriction_eq {V : Type} (f : CNF V) (s : Bool) :
    (formula f).filterMap (ResidualBijectionBarrier.restrictClause (fun _ => s)) = residual f s := by
  rw [formula, List.filterMap_append, ResidualBijectionBarrier.restrict_relabel]
  cases s <;> simp [ResidualBijectionBarrier.restrictClause, residual, chosen]

private theorem eval_clause_append {V : Type} (a : V → Bool) (l r : Clause V) :
    Clause.eval a (l ++ r) = (Clause.eval a l || Clause.eval a r) := by
  simp [Clause.eval, List.any_append]

private theorem eval_parts {V : Type} (a : V → Bool) (c : Clause V) :
    (Clause.eval a (c.take 1) || Clause.eval a (c.drop 1)) = Clause.eval a c := by
  rw [← eval_clause_append, List.take_append_drop]

private theorem pair_spec {V : Type} (f : CNF V) (a : Variable f → Bool) (i : Fin f.length) :
    (pair f i).eval a = true ↔
      ((a (flag .pass) || Clause.eval (a ∘ rawVar) ((f.get i).take 1)) || a (auxVar i)) = true ∧
      (!a (auxVar i) || Clause.eval (a ∘ rawVar) ((f.get i).drop 1)) = true := by
  simp [pair, eval_clause_append, Bool.or_assoc]

private theorem common_spec {V : Type} (f : CNF V) (a : Variable f → Bool) :
    (common f).eval a = true ↔ a (flag .pass) = (!a (flag .left) || a (flag .right)) ∧
      ∀ i, (pair f i).eval a = true := by
  simp [common, orGate_eval, CNF.eval_flatMap_eq_true_iff, List.mem_finRange]

private theorem residual_spec {V : Type} (f : CNF V) (s : Bool) (a : Variable f → Bool) :
    (residual f s).eval a = true ↔ (common f).eval a = true ∧ a (flag (chosen s)) = true := by
  simp [residual]

private theorem project_if_enabled {V : Type} (f : CNF V) (a : Variable f → Bool)
    (h : (common f).eval a = true) (disabled : a (flag .pass) = false) :
    f.eval (a ∘ rawVar) = true := by
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c hc
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
  have hit := (pair_spec f a i).mp (((common_spec f a).mp h).2 i)
  rw [← eval_parts]
  cases choice : a (auxVar i)
  · have first : Clause.eval (a ∘ rawVar) ((f.get i).take 1) = true := by
      simpa [choice, disabled] using hit.1
    exact Bool.or_eq_true_iff.mpr (Or.inl first)
  · have last : Clause.eval (a ∘ rawVar) ((f.get i).drop 1) = true := by
      simpa [choice] using hit.2
    exact Bool.or_eq_true_iff.mpr (Or.inr last)

def extend {V : Type} (f : CNF V) (left right : Bool) (x : V → Bool) : Variable f → Bool
  | .inl .left => left
  | .inl .right => right
  | .inl .pass => (!left || right)
  | .inr (.inl v) => x v
  | .inr (.inr i) => !((!left || right) || Clause.eval x ((f.get i).take 1))

private theorem extend_valid {V : Type} (f : CNF V) (left right : Bool) (x : V → Bool)
    (ok : (!left || right) = true ∨ f.eval x = true) :
    (common f).eval (extend f left right x) = true := by
  apply (common_spec _ _).mpr
  refine ⟨rfl, fun i => (pair_spec _ _ _).mpr ?_⟩
  let g := (!left || right)
  let h := Clause.eval x ((f.get i).take 1)
  let t := Clause.eval x ((f.get i).drop 1)
  change ((g || h) || !(g || h)) = true ∧ (!!(g || h) || t) = true
  constructor
  · cases g <;> cases h <;> decide
  · simp only [Bool.not_not, Bool.or_assoc]
    change (g || (Clause.eval x ((f.get i).take 1) || Clause.eval x ((f.get i).drop 1))) = true
    rw [eval_parts]
    rcases ok with disabled | sat
    · change g = true at disabled
      simp [disabled]
    · have applies := (CNF.eval_eq_true_iff _ _).mp sat (f.get i) (List.get_mem f i)
      exact Bool.or_eq_true_iff.mpr (Or.inr applies)

def Implies {V : Type} (f : CNF V) (source target : Bool) : Prop :=
  ∀ a, (residual f source).eval a = true → (residual f target).eval a = true

theorem both_satisfiable {V : Type} (f : CNF V) (s : Bool) : (residual f s).Satisfiable := by
  refine ⟨extend f true true (fun _ => false), (residual_spec _ _ _).mpr ⟨?_, ?_⟩⟩
  · exact extend_valid f true true _ (Or.inl rfl)
  · cases s <;> rfl

theorem right_does_not_imply_left {V : Type} (f : CNF V) : ¬Implies f true false := by
  intro imp
  let a := extend f false true (fun _ => false)
  have right : (residual f true).eval a = true :=
    (residual_spec _ _ _).mpr ⟨extend_valid f false true _ (Or.inl rfl), rfl⟩
  exact Bool.false_ne_true ((residual_spec _ _ _).mp (imp a right)).2

theorem left_implies_right_iff_unsat {V : Type} (f : CNF V) :
    Implies f false true ↔ ¬f.Satisfiable := by
  constructor
  · rintro imp ⟨x, sat⟩
    let a := extend f true false x
    have left : (residual f false).eval a = true :=
      (residual_spec _ _ _).mpr ⟨extend_valid f true false x (Or.inr sat), rfl⟩
    exact Bool.false_ne_true ((residual_spec _ _ _).mp (imp a left)).2
  · intro unsat a h
    obtain ⟨base, left⟩ := (residual_spec _ _ _).mp h
    apply (residual_spec _ _ _).mpr
    refine ⟨base, ?_⟩
    change a (flag .right) = true
    change a (flag .left) = true at left
    cases right : a (flag .right) with
    | true => rfl
    | false =>
      have disabled := (common_spec _ _).mp base |>.1
      rw [left, right] at disabled
      exact False.elim (unsat ⟨_, project_if_enabled f a base disabled⟩)

/-- At one selector, exact context-independent choice of a single surviving
    branch is equivalent to refuting the original formula. -/
theorem oneRepresentative_iff_unsat {V : Type} (f : CNF V) :
    (∃ survivor, ∀ s, Implies f s survivor) ↔ ¬f.Satisfiable := by
  constructor
  · rintro ⟨survivor, covers⟩
    cases survivor with
    | false => exact False.elim (right_does_not_imply_left f (covers true))
    | true => exact (left_implies_right_iff_unsat f).mp (covers false)
  · intro unsat
    refine ⟨true, fun s => ?_⟩
    cases s with
    | false => exact (left_implies_right_iff_unsat f).mpr unsat
    | true => exact fun _ h => h

theorem oneForEveryContext_iff_unsat {V : Type} (f : CNF V) :
    (∃ survivor, ∀ context : (Variable f → Bool) → Prop,
      (∃ s a, (residual f s).eval a = true ∧ context a) ↔
      (∃ a, (residual f survivor).eval a = true ∧ context a)) ↔ ¬f.Satisfiable := by
  rw [← oneRepresentative_iff_unsat]
  constructor
  · rintro ⟨survivor, preserves⟩
    refine ⟨survivor, fun s a h => ?_⟩
    obtain ⟨_, holds, rfl⟩ := (preserves (a = ·)).mp ⟨s, a, h, rfl⟩
    exact holds
  · rintro ⟨survivor, covers⟩
    refine ⟨survivor, fun context => ⟨?_, ?_⟩⟩
    · rintro ⟨s, a, h, ctx⟩
      exact ⟨a, covers s a h, ctx⟩
    · rintro ⟨a, h, ctx⟩
      exact ⟨survivor, a, h, ctx⟩

theorem formula_length {V : Type} (f : CNF V) : (formula f).length = 2 * f.length + 5 := by
  have each (l : List (Fin f.length)) : (l.flatMap (pair f)).length = 2 * l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp [pair]
      omega
  simp only [formula, CNF.relabel, List.length_append, List.length_map, common, each,
    List.length_finRange, orGate, List.length_cons, List.length_nil]
  omega

theorem formula_width {V : Type} {f : CNF V} (h : WidthThree f) : WidthThree (formula f) := by
  intro c hc
  rcases List.mem_append.mp hc with tagged | switch
  · obtain ⟨old, ho, rfl⟩ := List.mem_map.mp tagged
    rcases List.mem_append.mp ho with fixed | encoded
    · simp only [orGate, List.mem_cons, List.not_mem_nil, or_false] at fixed
      rcases fixed with rfl | rfl | rfl <;> simp [Clause.relabel]
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp encoded
      have length := h (f.get i) (List.get_mem f i)
      simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;>
        simp only [Clause.relabel, List.length_map, List.length_append, List.length_cons,
          List.length_nil, List.length_take, List.length_drop] <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at switch
    rcases switch with rfl | rfl <;> simp

end DirectedRepresentativeHardness

#print axioms DirectedRepresentativeHardness.both_satisfiable
#print axioms DirectedRepresentativeHardness.oneForEveryContext_iff_unsat
#print axioms DirectedRepresentativeHardness.formula_length
#print axioms DirectedRepresentativeHardness.formula_width
