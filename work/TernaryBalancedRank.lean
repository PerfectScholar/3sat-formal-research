import BalancedCutRank

/-! One fresh variable gives exactly three distinct variables per clause. -/
namespace TernaryBalancedRank

open AffinePivotDefect (F₂)
open AffineHullBlindCNF (decode)
open LinearResidualOrder InducedMatchingRank BalancedCutRank
open Cslib.Logic.PL Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private def signedClauses (e : V × V) : CNF (Option V) :=
  [[(some e.1, true), (some e.2, true), (none, true)],
   [(some e.1, true), (some e.2, true), (none, false)]]

noncomputable def native3CNF (G : SimpleGraph V) [DecidableRel G.Adj] : CNF (Option V) :=
  ((univ : Finset (V × V)).filter fun e => G.Adj e.1 e.2).toList.flatMap signedClauses

def reduce (x : Assign (Option V)) : Assign V := x ∘ some

noncomputable def indicator3 (G : SimpleGraph V) (x : Assign (Option V)) : F₂ :=
  indicator G (reduce x)

omit [DecidableEq V] in
theorem native_eval (G : SimpleGraph V) [DecidableRel G.Adj] (x : Assign (Option V)) :
    (native3CNF G).eval (decode x) = true ↔ indicator3 G x = 1 := by
  have localEval (e : V × V) :
      (signedClauses e).eval (decode x) = true ↔ x (some e.1) = 1 ∨ x (some e.2) = 1 := by
    by_cases h : x none = 1 <;>
      simp [signedClauses, CNF.eval, Clause.eval, Literal.eval, decode, Bool.or_eq_true, h]
  simp [native3CNF, CNF.eval_flatMap_eq_true_iff, localEval,
    indicator3, indicator_eq_one, Satisfies, reduce]

omit [DecidableEq V] in
theorem clause_arity (G : SimpleGraph V) [DecidableRel G.Adj]
    (clause : Clause (Option V)) (member : clause ∈ native3CNF G) :
    clause.length = 3 ∧ (clause.map Prod.fst).Nodup := by
  obtain ⟨e, present, inPair⟩ := List.mem_flatMap.mp member
  have adj : G.Adj e.1 e.2 := (mem_filter.mp (mem_toList.mp present)).2
  simp only [signedClauses, List.mem_cons, List.not_mem_nil, or_false] at inPair
  rcases inPair with rfl | rfl <;> simp [adj.ne]

theorem clause_count (G : SimpleGraph V) [DecidableRel G.Adj] (D : Nat)
    (degree : ∀ v, (neighbors G v).card ≤ D) :
    (native3CNF G).length ≤ 2 * (Fintype.card V * D) := by
  let edges := (univ : Finset (V × V)).filter fun e => G.Adj e.1 e.2
  let edgesFrom (v : V) := (neighbors G v).image fun w => (v, w)
  have cover : edges ⊆ univ.biUnion edgesFrom := by
    intro e present
    have adj := (mem_filter.mp present).2
    exact mem_biUnion.mpr ⟨e.1, mem_univ _, mem_image.mpr
      ⟨e.2, mem_filter.mpr ⟨mem_univ _, adj⟩, rfl⟩⟩
  have count : edges.card ≤ Fintype.card V * D := by
    rw [← card_univ]
    exact (card_le_card cover).trans (card_biUnion_le_card_mul _ _ D
      (fun v _ => card_image_le.trans (degree v)))
  have pairLength (es : List (V × V)) : (es.flatMap signedClauses).length = 2 * es.length := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp [signedClauses, ih, Nat.mul_succ, Nat.add_comm]
      omega
  unfold native3CNF
  rw [pairLength, length_toList]
  exact Nat.mul_le_mul_left 2 count

omit [DecidableEq V] in
theorem all_ones_model (G : SimpleGraph V) [DecidableRel G.Adj] :
    (native3CNF G).eval (fun _ => true) = true := by
  have model : Satisfies G (reduce (fun _ => (1 : F₂))) := fun _ _ _ => Or.inl rfl
  have allTrue : decode (fun _ : Option V => (1 : F₂)) = (fun _ => true) := by
    funext v
    simp [decode]
  rw [← allTrue, native_eval]
  exact (indicator_eq_one _ _).mpr model

omit [Fintype V] [DecidableEq V] in
private theorem idFilterInj (a b : Option V) (v : V)
    (ha : v ∈ id a) (hb : v ∈ id b) : a = b := by
  have sameA : a = some v := by simpa only [id_eq, Option.mem_def] using ha
  have sameB : b = some v := by simpa only [id_eq, Option.mem_def] using hb
  exact sameA.trans sameB.symm

omit [Fintype V] [DecidableEq V] in
def cutProject (seen : Finset (Option V)) : Finset V := seen.filterMap id idFilterInj

omit [Fintype V] [DecidableEq V] in
@[simp] theorem cutProject_mem (seen : Finset (Option V)) (v : V) :
    v ∈ cutProject seen ↔ some v ∈ seen := by
  simp [cutProject]

omit [Fintype V] in
private theorem reduce_plug (seen : Finset (Option V)) (x y : Assign (Option V)) :
    reduce (plug seen x y) = plug (cutProject seen) (reduce x) (reduce y) := by
  funext v
  simp [reduce, plug]

private def lift (x : Assign V) : Assign (Option V)
  | none => 1
  | some v => x v

theorem preserves_cut_rank (G : SimpleGraph V) (seen : Finset (Option V)) :
    cutRank (residual (indicator3 G) seen) =
      cutRank (residual (indicator G) (cutProject seen)) := by
  have factor (x y : Assign (Option V)) : residual (indicator3 G) seen x y =
      (1 : F₂) * residual (indicator G) (cutProject seen) (reduce x) (reduce y) * 1 := by
    unfold residual indicator3
    rw [reduce_plug, one_mul, mul_one]
  exact cut_rank_factored _ _ reduce reduce (fun _ => 1) (fun _ => 1)
    factor (fun x => ⟨lift x, rfl, rfl⟩) (fun x => ⟨lift x, rfl, rfl⟩)

omit [Fintype V] [DecidableEq V] in
private theorem projected_prefix (order : List (Option V)) (k : Nat) :
    ∃ before rest, before ++ rest = order ∧
      before.filterMap id = (order.filterMap id).take k := by
  induction order generalizing k with
  | nil => exact ⟨[], [], rfl, by simp⟩
  | cons v tail ih =>
    cases k with
    | zero => exact ⟨[], v :: tail, rfl, rfl⟩
    | succ k =>
      cases v with
      | none =>
        obtain ⟨before, rest, orderEq, small⟩ := ih (k + 1)
        exact ⟨none :: before, rest, by simp [orderEq], by simpa using small⟩
      | some v =>
        obtain ⟨before, rest, orderEq, small⟩ := ih k
        refine ⟨some v :: before, rest, by simp [orderEq], ?_⟩
        change v :: before.filterMap id = v :: (tail.filterMap id).take k
        rw [small]

omit [Fintype V] in
private theorem project_toFinset (order : List (Option V)) :
    cutProject order.toFinset = (order.filterMap id).toFinset := by
  ext v
  simp

theorem every_order_rank_lower (G : SimpleGraph V) [DecidableRel G.Adj] (D minimum : Nat)
    (degree : ∀ v, (neighbors G v).card ≤ D)
    (expands : ∀ seen : Finset V, seen.card = Fintype.card V / 2 → minimum ≤ (crossing G seen).card)
    (order : List (Option V)) (nodup : order.Nodup) (complete : ∀ v, v ∈ order) :
    ∃ before rest, before ++ rest = order ∧
      2 ^ (minimum / cap D) ≤ cutRank (residual (indicator3 G) (after ∅ before)) := by
  let original := order.filterMap id
  have all (v : V) : v ∈ original := List.mem_filterMap.mpr ⟨some v, complete _, rfl⟩
  have lower := balanced_rank_lower G D minimum degree expands original
    (nodup.filterMap idFilterInj) all
  obtain ⟨before, rest, orderEq, small⟩ := projected_prefix order (Fintype.card V / 2)
  refine ⟨before, rest, orderEq, ?_⟩
  rw [preserves_cut_rank, after_eq_union, union_empty, project_toFinset, small]
  simpa only [after_eq_union, union_empty] using lower

theorem vertex_expansion_lower (G : SimpleGraph V) [DecidableRel G.Adj] (D minimum : Nat)
    (degree : ∀ v, (neighbors G v).card ≤ D)
    (expands : ∀ seen : Finset V, seen.card = Fintype.card V / 2 →
      minimum ≤ (outsideNeighbors G seen).card)
    (order : List (Option V)) (nodup : order.Nodup) (complete : ∀ v, v ∈ order) :
    ∃ before rest, before ++ rest = order ∧
      2 ^ (minimum / cap D) ≤ cutRank (residual (indicator3 G) (after ∅ before)) :=
  every_order_rank_lower G D minimum degree
    (fun seen half => (expands seen half).trans (outsideNeighbors_card G seen))
    order nodup complete

end TernaryBalancedRank

#print axioms TernaryBalancedRank.native_eval
#print axioms TernaryBalancedRank.clause_arity
#print axioms TernaryBalancedRank.clause_count
#print axioms TernaryBalancedRank.all_ones_model
#print axioms TernaryBalancedRank.preserves_cut_rank
#print axioms TernaryBalancedRank.every_order_rank_lower
#print axioms TernaryBalancedRank.vertex_expansion_lower
