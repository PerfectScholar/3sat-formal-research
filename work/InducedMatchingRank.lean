import PairedClauseCut
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! Induced crossing matchings give independent residual functions. -/
namespace InducedMatchingRank

open AffinePivotDefect (F₂ bit_cases)
open AffineHullBlindCNF (decode)
open LinearResidualOrder
open BipartiteResidualRank (table matching_rank)
open PairedClauseCut (bitOr singleton_table_or)
open Cslib.Logic.PL Finset
open scoped BigOperators

variable {V I : Type}

def Satisfies (G : SimpleGraph V) (x : Assign V) : Prop :=
  ∀ u v, G.Adj u v → x u = 1 ∨ x v = 1

noncomputable def indicator (G : SimpleGraph V) (x : Assign V) : F₂ := by
  classical
  exact if Satisfies G x then 1 else 0

theorem indicator_eq_one (G : SimpleGraph V) (x : Assign V) :
    indicator G x = 1 ↔ Satisfies G x := by
  classical
  by_cases h : Satisfies G x <;> simp [indicator, h]

noncomputable def nativeCNF [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : CNF V :=
  ((univ : Finset (V × V)).filter fun e => G.Adj e.1 e.2).toList.map
    (fun e => [(e.1, true), (e.2, true)])

theorem native_eval [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : Assign V) :
    (nativeCNF G).eval (decode x) = true ↔ indicator G x = 1 := by
  rw [indicator_eq_one]
  simp [nativeCNF, CNF.eval_map_eq_true_iff, Clause.eval, Literal.eval,
    decode, Bool.or_eq_true, Satisfies]

private noncomputable def extend (endpoints : I → V) (x : I → F₂) (v : V) : F₂ := by
  classical
  exact if present : ∃ i, endpoints i = v then x (Classical.choose present) else 1

private theorem extend_at (endpoints : I → V) (inj : Function.Injective endpoints)
    (x : I → F₂) (i : I) : extend endpoints x (endpoints i) = x i := by
  classical
  have present : ∃ j, endpoints j = endpoints i := ⟨i, rfl⟩
  unfold extend
  rw [dite_eq_left present, inj (Classical.choose_spec present)]

private theorem extend_outside (endpoints : I → V) (x : I → F₂) (v : V)
    (absent : ¬ ∃ i, endpoints i = v) : extend endpoints x v = 1 := by
  classical
  simp [extend, absent]

def bitEndpoint (left right : I → V) (i : I) (side : Bool) : V :=
  if side then right i else left i

private theorem paired_product_one [Fintype I] (x y : I → F₂) :
    (∏ i, bitOr (x i) (y i)) = 1 ↔ ∀ i, x i = 1 ∨ y i = 1 := by
  have localOr (i : I) : bitOr (x i) (y i) = 1 ↔ x i = 1 ∨ y i = 1 := by
    rcases bit_cases (x i) with h | h <;> simp [bitOr, h]
  constructor
  · intro all i
    apply (localOr i).mp
    rcases bit_cases (bitOr (x i) (y i)) with h | h
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) h] at all
      exact (zero_ne_one all).elim
    · exact h
  · intro localValue
    exact Finset.prod_eq_one fun i _ => (localOr i).mpr (localValue i)

/-- The only edges on the selected vertices join the two endpoints of one pair. -/
structure CrossingMatching [DecidableEq V] (G : SimpleGraph V) (seen : Finset V)
    (I : Type) where
  left : I → V
  right : I → V
  left_inj : Function.Injective left
  right_inj : Function.Injective right
  left_seen : ∀ i, left i ∈ seen
  right_unseen : ∀ i, right i ∉ seen
  adjacent : ∀ i, G.Adj (left i) (right i)
  no_other : ∀ i j a b, G.Adj (bitEndpoint left right i a) (bitEndpoint left right j b) →
    i = j

variable [DecidableEq V]

theorem restrict_to_pairs (G : SimpleGraph V) (seen : Finset V) [Fintype I]
    (m : CrossingMatching G seen I) (x y : I → F₂) :
    residual (indicator G) seen (extend m.left x) (extend m.right y) =
      ∏ i, bitOr (x i) (y i) := by
  let z := plug seen (extend m.left x) (extend m.right y)
  have lx (i : I) : z (m.left i) = x i := by
    change plug seen (extend m.left x) (extend m.right y) (m.left i) = _
    rw [plug, ite_eq_left (m.left_seen i), extend_at _ m.left_inj]
  have ry (i : I) : z (m.right i) = y i := by
    change plug seen (extend m.left x) (extend m.right y) (m.right i) = _
    rw [plug, ite_eq_right (m.right_unseen i), extend_at _ m.right_inj]
  have outside (v : V) (absent : ¬ ∃ i b, bitEndpoint m.left m.right i b = v) : z v = 1 := by
    have notLeft : ¬ ∃ i, m.left i = v := by
      rintro ⟨i, hi⟩
      exact absent ⟨i, false, hi⟩
    have notRight : ¬ ∃ i, m.right i = v := by
      rintro ⟨i, hi⟩
      exact absent ⟨i, true, hi⟩
    simp [z, plug, extend_outside _ _ _ notLeft, extend_outside _ _ _ notRight]
  have satisfied : Satisfies G z ↔ ∀ i, x i = 1 ∨ y i = 1 := by
    constructor
    · intro h i
      simpa only [lx, ry] using h (m.left i) (m.right i) (m.adjacent i)
    · classical
      intro localValue u v adj
      by_cases first : ∃ i a, bitEndpoint m.left m.right i a = u
      · by_cases second : ∃ j b, bitEndpoint m.left m.right j b = v
        · obtain ⟨i, a, rfl⟩ := first
          obtain ⟨j, b, rfl⟩ := second
          have equal := m.no_other i j a b adj
          subst j
          cases a <;> cases b
          · exact (G.irrefl adj).elim
          · change z (m.left i) = 1 ∨ z (m.right i) = 1
            rw [lx, ry]
            exact localValue i
          · change z (m.right i) = 1 ∨ z (m.left i) = 1
            rw [lx, ry]
            exact (localValue i).symm
          · exact (G.irrefl adj).elim
        · exact Or.inr (outside v second)
      · exact Or.inl (outside u first)
  change indicator G z = _
  have eqOne : indicator G z = 1 ↔ (∏ i, bitOr (x i) (y i)) = 1 :=
    (indicator_eq_one G z).trans (satisfied.trans (paired_product_one x y).symm)
  rcases bit_cases (indicator G z) with h | h <;>
    rcases bit_cases (∏ i, bitOr (x i) (y i)) with k | k <;>
    simp [h, k] at eqOne ⊢

theorem crossing_matching_rank [Fintype V] [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) (seen : Finset V) (m : CrossingMatching G seen I) :
    2 ^ Fintype.card I ≤ cutRank (residual (indicator G) seen) := by
  have reduced := cut_rank_restrict (residual (indicator G) seen) (extend m.left) (extend m.right)
  have eqTable :
      (fun x y => residual (indicator G) seen (extend m.left x) (extend m.right y)) =
        table (fun i : I => ({i} : Finset I)) := by
    funext x y
    rw [restrict_to_pairs G seen m, singleton_table_or]
  rw [eqTable, matching_rank] at reduced
  exact reduced

end InducedMatchingRank

#print axioms InducedMatchingRank.native_eval
#print axioms InducedMatchingRank.crossing_matching_rank
