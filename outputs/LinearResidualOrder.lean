import BooleanPatternSpan
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The residual row span is the minimum linear dimension at an ordered cut. -/

namespace LinearResidualOrder

open AffinePivotDefect (F₂)
open Module Submodule

noncomputable section

variable {P S : Type}

def cutSpace (table : P → S → F₂) : Submodule F₂ (S → F₂) :=
  Submodule.span F₂ (Set.range table)

def cutRank (table : P → S → F₂) : Nat := finrank F₂ (cutSpace table)

structure CutModel (table : P → S → F₂) (E : Type) [AddCommGroup E] [Module F₂ E] where
  state : P → E
  suffix : E →ₗ[F₂] (S → F₂)
  correct : ∀ p, suffix (state p) = table p

def canonical (table : P → S → F₂) : CutModel table (cutSpace table) where
  state p := ⟨table p, Submodule.subset_span ⟨p, rfl⟩⟩
  suffix := (cutSpace table).subtype
  correct _ := rfl

theorem cut_rank_le {E : Type} [AddCommGroup E] [Module F₂ E] [FiniteDimensional F₂ E]
    [Fintype S] {table : P → S → F₂} (machine : CutModel table E) :
    cutRank table ≤ finrank F₂ E := by
  have included : cutSpace table ≤ machine.suffix.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact ⟨machine.state p, machine.correct p⟩
  exact (Submodule.finrank_mono included).trans machine.suffix.finrank_range_le

def precompose {Q : Type} (f : Q → S) : (S → F₂) →ₗ[F₂] (Q → F₂) where
  toFun g := g ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cut_rank_restrict {Q R : Type} [Fintype S] [Fintype R]
    (table : P → S → F₂) (left : Q → P) (right : R → S) :
    cutRank (fun p r => table (left p) (right r)) ≤ cutRank table := by
  let allowed := precompose right
  have included : cutSpace (fun p r => table (left p) (right r)) ≤ (cutSpace table).map allowed := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact ⟨table (left p), Submodule.subset_span ⟨left p, rfl⟩, rfl⟩
  exact (Submodule.finrank_mono included).trans (Submodule.finrank_map_le allowed _)

theorem cut_rank_factored {Q R : Type} [Fintype S] [Fintype R]
    (core : P → S → F₂) (whole : Q → R → F₂)
    (leftCoord : Q → P) (suffix : R → S) (leftWeight : Q → F₂) (rightWeight : R → F₂)
    (factor : ∀ q r, whole q r = leftWeight q * core (leftCoord q) (suffix r) * rightWeight r)
    (leftLift : ∀ p, ∃ q, leftCoord q = p ∧ leftWeight q = 1)
    (rightLift : ∀ s, ∃ r, suffix r = s ∧ rightWeight r = 1) :
    cutRank whole = cutRank core := by
  classical
  apply le_antisymm
  · let carry : (S → F₂) →ₗ[F₂] (R → F₂) :=
      { toFun := fun v r => v (suffix r) * rightWeight r
        map_add' := by
          intro x y
          funext r
          exact add_mul _ _ _
        map_smul' := by
          intro c v
          funext r
          exact mul_assoc _ _ _ }
    let machine : CutModel whole (cutSpace core) :=
      { state := fun q => leftWeight q • (canonical core).state (leftCoord q)
        suffix := carry.comp (cutSpace core).subtype
        correct := by
          intro q
          funext r
          change (leftWeight q * core (leftCoord q) (suffix r)) * rightWeight r = whole q r
          exact (factor q r).symm }
    exact cut_rank_le machine
  · choose left leftFits using leftLift
    choose right rightFits using rightLift
    have restriction : (fun p s => whole (left p) (right s)) = core := by
      funext p s
      rw [factor, (leftFits p).1, (leftFits p).2, (rightFits s).1, (rightFits s).2, one_mul, mul_one]
    rw [← restriction]
    exact cut_rank_restrict whole left right

variable {V : Type} [DecidableEq V]

abbrev Assign (V : Type) := V → F₂

def plug (seen : Finset V) (x y : Assign V) (i : V) : F₂ :=
  if i ∈ seen then x i else y i

def residual (f : Assign V → F₂) (seen : Finset V) (x y : Assign V) : F₂ :=
  f (plug seen x y)

abbrev Layer (f : Assign V → F₂) (seen : Finset V) :=
  cutSpace (residual f seen)

def state (f : Assign V → F₂) (seen : Finset V) (x : Assign V) : Layer f seen :=
  (canonical (residual f seen)).state x

private theorem plug_update_seen (seen : Finset V) (x y : Assign V) {v : V}
    (known : v ∈ seen) (b : F₂) :
    plug seen x (Function.update y v b) = plug seen x y := by
  funext i
  by_cases same : i = v
  · subst i
    simp [plug, known]
  · simp [plug, same]

private theorem plug_insert_fresh (seen : Finset V) (x y : Assign V) {v : V}
    (fresh : v ∉ seen) (b : F₂) :
    plug seen x (Function.update y v b) =
      plug (insert v seen) (Function.update x v b) y := by
  funext i
  by_cases same : i = v
  · subst i
    simp [plug, fresh]
  · simp [plug, same]

def advance (f : Assign V → F₂) (seen : Finset V) (v : V) (b : F₂) :
    Layer f seen →ₗ[F₂] Layer f (insert v seen) := by
  let read := precompose (fun y : Assign V => Function.update y v b)
  have maps : Layer f seen ≤ (Layer f (insert v seen)).comap read := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change read (residual f seen x) ∈ Layer f (insert v seen)
    apply Submodule.subset_span
    by_cases prior : v ∈ seen
    · refine ⟨x, ?_⟩
      funext y
      change f (plug (insert v seen) x y) = f (plug seen x (Function.update y v b))
      rw [Finset.insert_eq_of_mem prior, plug_update_seen seen x y prior]
    · refine ⟨Function.update x v b, ?_⟩
      funext y
      change f (plug (insert v seen) (Function.update x v b) y) =
        f (plug seen x (Function.update y v b))
      rw [plug_insert_fresh seen x y prior]
  exact read.restrict fun _ hx => maps hx

theorem advance_state (f : Assign V → F₂) (seen : Finset V) (v : V) (x : Assign V) :
    advance f seen v (x v) (state f seen x) = state f (insert v seen) x := by
  apply Subtype.ext
  funext y
  change f (plug seen x (Function.update y v (x v))) = f (plug (insert v seen) x y)
  by_cases prior : v ∈ seen
  · rw [Finset.insert_eq_of_mem prior, plug_update_seen seen x y prior]
  · rw [plug_insert_fresh seen x y prior, Function.update_eq_self]

def after (seen : Finset V) (order : List V) : Finset V :=
  order.foldl (fun earlier v => insert v earlier) seen

def run (f : Assign V → F₂) (x : Assign V) :
    (seen : Finset V) → (order : List V) → Layer f seen → Layer f (after seen order)
  | _, [], before => before
  | seen, v :: tail, before =>
    run f x (insert v seen) tail (advance f seen v (x v) before)

theorem run_state (f : Assign V → F₂) (x : Assign V) (seen : Finset V) (order : List V) :
    run f x seen order (state f seen x) = state f (after seen order) x := by
  induction order generalizing seen with
  | nil => rfl
  | cons v tail ih =>
    change run f x (insert v seen) tail (advance f seen v (x v) (state f seen x)) = _
    rw [advance_state, ih]
    rfl

theorem after_eq_union (seen : Finset V) (order : List V) :
    after seen order = order.toFinset ∪ seen := by
  induction order generalizing seen with
  | nil => simp [after]
  | cons v tail ih =>
    change after (insert v seen) tail = _
    rw [ih]
    ext i
    simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
    tauto

def initial (f : Assign V → F₂) : Layer f ∅ := state f ∅ 0

theorem initial_state (f : Assign V → F₂) (x : Assign V) : initial f = state f ∅ x := by
  apply Subtype.ext
  funext y
  change f (plug ∅ (0 : Assign V) y) = f (plug ∅ x y)
  congr 1

def read (f : Assign V → F₂) (seen : Finset V) (y : Assign V) : Layer f seen →ₗ[F₂] F₂ where
  toFun p := p.val y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_run (f : Assign V → F₂) (order : List V) (complete : ∀ v, v ∈ order)
    (x y : Assign V) :
    read f (after ∅ order) y (run f x ∅ order (initial f)) = f x := by
  rw [initial_state f x, run_state]
  change f (plug (after ∅ order) x y) = f x
  have fixed : plug (after ∅ order) x y = x := by
    funext i
    simp [plug, after_eq_union, complete i]
  rw [fixed]

end
end LinearResidualOrder

#print axioms LinearResidualOrder.cut_rank_le
#print axioms LinearResidualOrder.cut_rank_restrict
#print axioms LinearResidualOrder.cut_rank_factored
#print axioms LinearResidualOrder.advance_state
#print axioms LinearResidualOrder.read_run
