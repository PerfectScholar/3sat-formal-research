import LocalWitnessRepair

/-! The all-order width lower bound survives removing all pure literals. -/
namespace SignedGraphRepair

open Cslib.Logic.PL Finset LocalWitnessRepair LinearResidualOrder
open AffinePivotDefect (F₂ bit_cases)
open AffineHullBlindCNF (decode)
open BalancedCutRank (neighbors crossing cap)
open TernaryBalancedRank (native3CNF indicator3 reduce)

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def edges : Finset (V × V) := univ.filter fun e => G.Adj e.1 e.2

private def positive (e : V × V) : Clause (Option V) :=
  [(some e.1, true), (some e.2, true), (none, true)]

private def negative (e : V × V) : Clause (Option V) :=
  [(some e.1, true), (some e.2, true), (none, false)]

private def guardClause (v : V) : Clause (Option V) := [(some v, false), (none, true)]

private noncomputable def guards : CNF (Option V) :=
  (univ : Finset V).toList.map guardClause

noncomputable def formula : CNF (Option V) := native3CNF G ++ guards

omit [DecidableEq V] in
private theorem graph_shape :
    native3CNF G = (edges G).toList.flatMap (fun e => [positive e, negative e]) := rfl

omit [DecidableEq V] in
private theorem edge_clause (e : V × V) (present : e ∈ (edges G).toList) (sign : Bool) :
    (if sign then positive e else negative e) ∈ native3CNF G := by
  rw [graph_shape]
  exact List.mem_flatMap.mpr ⟨e, present, by cases sign <;> simp⟩

omit [DecidableEq V] in
private theorem guard_member (v : V) : guardClause v ∈ guards :=
  List.mem_map.mpr ⟨v, mem_toList.mpr (mem_univ v), rfl⟩

def BothSigns (f : CNF (Option V)) (v : Option V) : Prop :=
  ∀ b : Bool, ∃ c ∈ f, (v, b) ∈ c

omit [DecidableEq V] in
theorem formula_both_signs (nonisolated : ∀ v, ∃ w, G.Adj v w)
    (anyEdge : ∃ v w, G.Adj v w) (v : Option V) : BothSigns (formula G) v := by
  intro b
  cases v with
  | none =>
    obtain ⟨u, w, adj⟩ := anyEdge
    have e : (u, w) ∈ (edges G).toList := mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, adj⟩)
    refine ⟨if b then positive (u, w) else negative (u, w),
      List.mem_append_left _ (edge_clause G _ e b), ?_⟩
    cases b <;> simp [positive, negative]
  | some v =>
    cases b with
    | false =>
      exact ⟨guardClause v, List.mem_append_right _ (guard_member v), by simp [guardClause]⟩
    | true =>
      obtain ⟨w, adj⟩ := nonisolated v
      have e : (v, w) ∈ (edges G).toList := mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, adj⟩)
      exact ⟨positive (v, w), List.mem_append_left _ (edge_clause G _ e true), by simp [positive]⟩

theorem discover_guard : discover (formula G) none true 1 = true := by
  apply (discover_iff _ _ _ _).mpr
  intro c member
  rcases List.mem_append.mp member with graph | guarded
  · rw [graph_shape] at graph
    obtain ⟨e, inEdges, kind⟩ := List.mem_flatMap.mp graph
    simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
    rcases kind with rfl | rfl
    · refine ⟨[], List.nil_subset _, by simp, ?_⟩
      intro a _ _
      simp [positive, Clause.eval_cons, Literal.eval, overwrite]
    · refine ⟨[positive e], ?_, by simp, ?_⟩
      · intro d hd
        obtain rfl := List.mem_singleton.mp hd
        exact List.mem_append_left _ (edge_clause G _ inEdges true)
      · intro a support input
        cases val : a none
        · simpa [positive, negative, overwrite, val] using support
        · simpa [negative, overwrite, val] using input
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp guarded
    refine ⟨[], List.nil_subset _, by simp, ?_⟩
    intro a _ _
    simp [guardClause, Clause.eval_cons, Literal.eval, overwrite]

noncomputable def binaryResidual : CNF (Option V) :=
  (edges G).toList.map (fun e => [(some e.1, true), (some e.2, true)])

theorem restrict_guard : restrict (formula G) none true = binaryResidual G := by
  rw [formula, graph_shape, LocalWitnessRepair.restrict, List.filterMap_append, List.filterMap_flatMap]
  simp [binaryResidual, positive, negative, guards, guardClause, restrictClause,
    List.filterMap_map, Function.comp_def]
  generalize (edges G).toList = es
  induction es with
  | nil => rfl
  | cons _ _ ih => simp [ih]

omit [DecidableEq V] in
theorem residual_has_model : (binaryResidual G).eval (fun _ => true) = true := by
  simp [binaryResidual, CNF.eval_map_eq_true_iff]

def enable (a : Assign (Option V)) : Assign (Option V) := Function.update a none 1

omit [Fintype V] in
private theorem reduce_enable (a : Assign (Option V)) : reduce (enable a) = reduce a := by
  funext v
  simp [reduce, enable]

omit [Fintype V] in
private theorem enable_plug (seen : Finset (Option V)) (x y : Assign (Option V)) :
    plug seen (enable x) (enable y) = enable (plug seen x y) := by
  funext v
  cases v <;> simp [plug, enable]

noncomputable def modelIndicator (a : Assign (Option V)) : F₂ :=
  if (formula G).eval (decode a) then 1 else 0

private theorem indicator_enable (a : Assign (Option V)) :
    modelIndicator G (enable a) = indicator3 G a := by
  have allGuards : (guards : CNF (Option V)).eval (decode (enable a)) = true := by
    simp [guards, guardClause, CNF.eval_map_eq_true_iff, decode, enable]
  have base : (native3CNF G).eval (decode (enable a)) = true ↔ indicator3 G a = 1 := by
    rw [TernaryBalancedRank.native_eval, indicator3, reduce_enable]
    rfl
  have eqOne : (formula G).eval (decode (enable a)) = true ↔ indicator3 G a = 1 := by
    simp [formula, allGuards, base]
  rcases bit_cases (indicator3 G a) with h | h <;> simp [modelIndicator, eqOne, h]

theorem cut_rank_lower (seen : Finset (Option V)) :
    cutRank (residual (indicator3 G) seen) ≤ cutRank (residual (modelIndicator G) seen) := by
  have eqTable : (fun x y => residual (modelIndicator G) seen (enable x) (enable y)) =
      residual (indicator3 G) seen := by
    funext x y
    unfold residual
    rw [enable_plug, indicator_enable]
  rw [← eqTable]
  exact cut_rank_restrict _ enable enable

theorem every_order_rank_lower (D minimum : Nat)
    (degree : ∀ v, (neighbors G v).card ≤ D)
    (expands : ∀ seen : Finset V, seen.card = Fintype.card V / 2 → minimum ≤ (crossing G seen).card)
    (order : List (Option V)) (nodup : order.Nodup) (complete : ∀ v, v ∈ order) :
    ∃ before rest, before ++ rest = order ∧
      2 ^ (minimum / cap D) ≤ cutRank (residual (modelIndicator G) (after ∅ before)) := by
  obtain ⟨before, rest, together, lower⟩ :=
    TernaryBalancedRank.every_order_rank_lower G D minimum degree expands order nodup complete
  exact ⟨before, rest, together, lower.trans (cut_rank_lower G _)⟩

end SignedGraphRepair

#print axioms SignedGraphRepair.formula_both_signs
#print axioms SignedGraphRepair.discover_guard
#print axioms SignedGraphRepair.restrict_guard
#print axioms SignedGraphRepair.residual_has_model
#print axioms SignedGraphRepair.every_order_rank_lower
