import LocalAffineRecognition
import Mathlib.LinearAlgebra.AffineSpace.Dimension

/-! A greatest fixed point of local affine-hull propagation, with an exact rank budget. -/

namespace AffineHullPropagation

open AffinePivotDefect (F₂)
open AffineSubspace Module

variable {V W : Type} [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]

structure Block (V W : Type) [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W] where
  view : V →ₗ[F₂] W
  allowed : Set W

def Satisfies (blocks : List (Block V W)) (x : V) : Prop :=
  ∀ b ∈ blocks, b.view x ∈ b.allowed

def localTable (b : Block V W) (ctx : AffineSubspace F₂ V) : Set W :=
  (ctx.map b.view.toAffineMap : Set W) ∩ b.allowed

def tighten (b : Block V W) (ctx : AffineSubspace F₂ V) : AffineSubspace F₂ V :=
  ctx ⊓ (affineSpan F₂ (localTable b ctx)).comap b.view.toAffineMap

theorem tighten_le (b : Block V W) (ctx : AffineSubspace F₂ V) : tighten b ctx ≤ ctx :=
  inf_le_left

theorem tighten_monotone (b : Block V W) : Monotone (tighten b) := by
  intro a c nested
  apply inf_le_inf nested
  have visibleSubset : localTable b a ⊆ localTable b c := by
    intro y hy
    obtain ⟨z, there, rfl⟩ := AffineSubspace.mem_map.mp hy.1
    exact ⟨AffineSubspace.mem_map_of_mem b.view.toAffineMap (nested there), hy.2⟩
  intro x member
  exact affineSpan_mono F₂ visibleSubset member

theorem tighten_preserves (b : Block V W) (ctx : AffineSubspace F₂ V) {x : V}
    (inside : x ∈ ctx) (allowed : b.view x ∈ b.allowed) : x ∈ tighten b ctx := by
  refine ⟨inside, ?_⟩
  apply subset_affineSpan F₂ _
  exact ⟨AffineSubspace.mem_map_of_mem b.view.toAffineMap inside, allowed⟩

theorem tighten_fixed_iff (b : Block V W) (ctx : AffineSubspace F₂ V) :
    tighten b ctx = ctx ↔ affineSpan F₂ (localTable b ctx) = ctx.map b.view.toAffineMap := by
  have hullLe : affineSpan F₂ (localTable b ctx) ≤ ctx.map b.view.toAffineMap :=
    affineSpan_le.mpr (fun _ h => h.1)
  constructor
  · intro fixed
    apply le_antisymm hullLe
    intro y visible
    obtain ⟨x, inside, rfl⟩ := AffineSubspace.mem_map.mp visible
    have reduced : x ∈ tighten b ctx := fixed.symm ▸ inside
    exact reduced.2
  · intro full
    apply le_antisymm (tighten_le b ctx)
    intro x inside
    exact ⟨inside, by
      change b.view.toAffineMap x ∈ affineSpan F₂ (localTable b ctx)
      rw [full]
      exact AffineSubspace.mem_map_of_mem b.view.toAffineMap inside⟩

theorem top_fixed_of_full_hull (b : Block V W)
    (full : affineSpan F₂ (b.view ⁻¹' b.allowed) = ⊤) :
    tighten b ⊤ = ⊤ := by
  apply (tighten_fixed_iff b ⊤).mpr
  have localExact : localTable b ⊤ = b.view.toAffineMap '' (b.view ⁻¹' b.allowed) := by
    ext y
    constructor
    · rintro ⟨visible, allowed⟩
      obtain ⟨x, _, value⟩ := AffineSubspace.mem_map.mp visible
      refine ⟨x, ?_, value⟩
      change b.view.toAffineMap x ∈ b.allowed
      rwa [value]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨AffineSubspace.mem_map_of_mem b.view.toAffineMap (by simp), hx⟩
  rw [localExact, ← AffineSubspace.map_span, full]

def sweep : List (Block V W) → AffineSubspace F₂ V → AffineSubspace F₂ V
  | [], ctx => ctx
  | b :: rest, ctx => sweep rest (tighten b ctx)

theorem sweep_le (blocks : List (Block V W)) (ctx : AffineSubspace F₂ V) :
    sweep blocks ctx ≤ ctx := by
  induction blocks generalizing ctx with
  | nil => exact le_rfl
  | cons b rest ih =>
    exact (ih (tighten b ctx)).trans (tighten_le b ctx)

theorem sweep_monotone (blocks : List (Block V W)) : Monotone (sweep blocks) := by
  induction blocks with
  | nil => exact monotone_id
  | cons b rest ih => exact ih.comp (tighten_monotone b)

theorem sweep_preserves (blocks : List (Block V W)) (ctx : AffineSubspace F₂ V) {x : V}
    (inside : x ∈ ctx) (holds : Satisfies blocks x) : x ∈ sweep blocks ctx := by
  induction blocks generalizing ctx with
  | nil => exact inside
  | cons b rest ih =>
    exact ih _ (tighten_preserves b ctx inside (holds b List.mem_cons_self))
      (fun q hq => holds q (List.mem_cons_of_mem _ hq))

theorem sweep_fixed_iff (blocks : List (Block V W)) (ctx : AffineSubspace F₂ V) :
    sweep blocks ctx = ctx ↔ ∀ b ∈ blocks, tighten b ctx = ctx := by
  induction blocks generalizing ctx with
  | nil => simp [sweep]
  | cons b rest ih =>
    constructor
    · intro fixed
      have head : tighten b ctx = ctx := by
        apply le_antisymm (tighten_le b ctx)
        have nested : sweep (b :: rest) ctx ≤ tighten b ctx := sweep_le rest (tighten b ctx)
        rwa [fixed] at nested
      have tail : sweep rest ctx = ctx := by
        change sweep rest (tighten b ctx) = ctx at fixed
        rwa [head] at fixed
      intro q hq
      rcases List.mem_cons.mp hq with rfl | member
      · exact head
      · exact (ih ctx).mp tail q member
    · intro all
      change sweep rest (tighten b ctx) = ctx
      rw [all b List.mem_cons_self]
      exact (ih ctx).mpr (fun q hq => all q (List.mem_cons_of_mem _ hq))

def rounds (blocks : List (Block V W)) (initial : AffineSubspace F₂ V) :
    Nat → AffineSubspace F₂ V
  | 0 => initial
  | j + 1 => sweep blocks (rounds blocks initial j)

theorem rounds_le (blocks : List (Block V W)) (initial : AffineSubspace F₂ V) (j : Nat) :
    rounds blocks initial j ≤ initial := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (sweep_le blocks _).trans ih

theorem rounds_preserve (blocks : List (Block V W)) (initial : AffineSubspace F₂ V) (j : Nat)
    {x : V} (inside : x ∈ initial) (holds : Satisfies blocks x) :
    x ∈ rounds blocks initial j := by
  induction j with
  | zero => exact inside
  | succ j ih => exact sweep_preserves blocks _ ih holds

noncomputable def budget (ctx : AffineSubspace F₂ V) : Nat := by
  classical
  exact if ctx = ⊥ then 0 else finrank F₂ ctx.direction + 1

theorem budget_strict [FiniteDimensional F₂ V] {a b : AffineSubspace F₂ V}
    (refined : a < b) : budget a < budget b := by
  classical
  have notEmpty : b ≠ ⊥ := ne_bot_of_gt (bot_le.trans_lt refined)
  by_cases empty : a = ⊥
  · simp [budget, empty, notEmpty]
  · have smaller := Submodule.finrank_lt_finrank_of_lt
      (AffineSubspace.direction_lt_of_nonempty refined ((nonempty_iff_ne_bot a).mpr empty))
    simpa [budget, empty, notEmpty] using Nat.succ_lt_succ smaller

theorem fixed_after_budget [FiniteDimensional F₂ V] (blocks : List (Block V W))
    (initial : AffineSubspace F₂ V) :
    sweep blocks (rounds blocks initial (budget initial)) = rounds blocks initial (budget initial) := by
  let ctx := rounds blocks initial
  let limit := budget initial
  change ctx (limit + 1) = ctx limit
  have stuck : ∀ n, ctx (n + 1) = ctx n → ∀ k, ctx (n + k + 1) = ctx (n + k) := by
    intro n fixed k
    induction k with
    | zero => exact fixed
    | succ k ih => exact congrArg (sweep blocks) ih
  by_contra changing
  have allChange (j : Nat) (bounded : j ≤ limit) : ctx (j + 1) < ctx j := by
    apply lt_of_le_of_ne (sweep_le blocks _)
    intro equal
    have same := stuck j equal (limit - j)
    rw [Nat.add_sub_of_le bounded] at same
    exact changing same
  have payments : ∀ j ≤ limit + 1, j + budget (ctx j) ≤ limit := by
    intro j
    induction j with
    | zero => simp [ctx, limit, rounds]
    | succ j ih =>
      intro bound
      have drop := budget_strict (allChange j (by omega))
      have previous := ih (by omega)
      omega
  have impossible := payments (limit + 1) le_rfl
  omega

noncomputable def close (blocks : List (Block V W)) (initial : AffineSubspace F₂ V) :
    AffineSubspace F₂ V := rounds blocks initial (budget initial)

theorem close_greatest [FiniteDimensional F₂ V] (blocks : List (Block V W))
    (initial q : AffineSubspace F₂ V) (under : q ≤ initial) (fixed : sweep blocks q = q) :
    q ≤ close blocks initial := by
  have nested : ∀ j, q ≤ rounds blocks initial j := by
    intro j
    induction j with
    | zero => exact under
    | succ j ih =>
      change q ≤ sweep blocks (rounds blocks initial j)
      rw [← fixed]
      exact sweep_monotone blocks ih
  exact nested _

theorem close_same_blocks [FiniteDimensional F₂ V] (left right : List (Block V W))
    (initial : AffineSubspace F₂ V) (same : ∀ b, b ∈ left ↔ b ∈ right) :
    close left initial = close right initial := by
  have order (a b : List (Block V W)) (included : ∀ x ∈ b, x ∈ a) :
      close a initial ≤ close b initial := by
    apply close_greatest b initial _ (rounds_le a initial _)
    apply (sweep_fixed_iff _ _).mpr
    intro block member
    exact (sweep_fixed_iff a _).mp (fixed_after_budget a initial) block (included block member)
  exact le_antisymm (order left right fun b hb => (same b).mpr hb)
    (order right left fun b hb => (same b).mp hb)

theorem close_exact_when_local_hulls_valid [FiniteDimensional F₂ V]
    (blocks : List (Block V W)) (initial : AffineSubspace F₂ V)
    (valid : ∀ b ∈ blocks, (affineSpan F₂ (localTable b (close blocks initial)) : Set W) ⊆ b.allowed)
    (x : V) : x ∈ close blocks initial ↔ x ∈ initial ∧ Satisfies blocks x := by
  have fixed : ∀ b ∈ blocks, tighten b (close blocks initial) = close blocks initial :=
    (sweep_fixed_iff blocks _).mp (fixed_after_budget blocks initial)
  constructor
  · intro inside
    refine ⟨rounds_le blocks initial _ inside, fun b hb => valid b hb ?_⟩
    rw [(tighten_fixed_iff b _).mp (fixed b hb)]
    exact AffineSubspace.mem_map_of_mem b.view.toAffineMap inside
  · rintro ⟨inside, holds⟩
    exact rounds_preserve blocks initial _ inside holds

end AffineHullPropagation

#print axioms AffineHullPropagation.tighten_fixed_iff
#print axioms AffineHullPropagation.top_fixed_of_full_hull
#print axioms AffineHullPropagation.rounds_preserve
#print axioms AffineHullPropagation.fixed_after_budget
#print axioms AffineHullPropagation.close_greatest
#print axioms AffineHullPropagation.close_same_blocks
#print axioms AffineHullPropagation.close_exact_when_local_hulls_valid
