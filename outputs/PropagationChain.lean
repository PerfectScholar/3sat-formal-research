import PropagationRepair

/-! The long support chain is recognized by propagation, but propagation is incomplete. -/
namespace PropagationChain

open Cslib.Logic.PL Finset ForwardKnowledge PropagationRepair WitnessRepairChain

attribute [local irreducible] PropagationRepair.branchKnown

private theorem chain_closed_contains (n : Nat) (base : Finset (Literal (Var n)))
    (fixed : Closed (compile (chain n)) base) (initial : (none, false) ∈ base)
    (j : Fin (n + 1)) : (some j, true) ∈ base := by
  have established : ∀ k (bound : k < n + 1), (some ⟨k, bound⟩, true) ∈ base := by
    intro k
    induction k with
    | zero =>
      intro _
      have slot := original_rule (chain n) (start n) (some 0, true)
        (by simp [chain]) (by simp [start])
      have body : (rule (start n) (some 0, true)).body = {(none, false)} := by
        simp [rule, start, opposite]
      have premises : (rule (start n) (some 0, true)).body ⊆ base := by
        rw [body]
        exact singleton_subset_iff.mpr initial
      exact derives_of_closed fixed slot premises
    | succ k ih =>
      intro bound
      let i : Fin n := ⟨k, by omega⟩
      have inChain : link i ∈ chain n := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
      have slot := original_rule (chain n) (link i) (some i.succ, true) inChain (by simp [link])
      have jump : (⟨k + 1, bound⟩ : Fin (n + 1)) = i.succ := Fin.ext rfl
      rw [jump]
      have body : (rule (link i) (some i.succ, true)).body = {(some i.castSucc, true)} := by
        simp [rule, link, opposite]
      have premises : (rule (link i) (some i.succ, true)).body ⊆ base := by
        rw [body]
        exact singleton_subset_iff.mpr (ih (by omega))
      exact derives_of_closed fixed slot premises
  exact established j.val j.isLt

theorem chain_fact (n : Nat) (j : Fin (n + 1)) :
    (some j, true) ∈ branchKnown (chain n) none true := by
  have initial : (none, false) ∈ branchKnown (chain n) none true := by
    simpa only [Bool.not_true] using branch_seed (chain n) (none : Var n) true
  have fixed := branch_closed (chain n) (none : Var n) true
  exact chain_closed_contains n _ fixed initial j

theorem restrict_chain (n : Nat) :
    LocalWitnessRepair.restrict (chain n) none true = [(some (Fin.last n), true)] :: links n := by
  have unchanged : (links n).filterMap (LocalWitnessRepair.restrictClause none true) = links n := by
    calc
      _ = (links n).map id := List.filterMap_eq_map_iff_forall_eq_some.mpr (by
        intro c present
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp present
        simp [LocalWitnessRepair.restrictClause, link])
      _ = _ := List.map_id _
  simp [LocalWitnessRepair.restrict, chain, start, finish, LocalWitnessRepair.restrictClause, unchanged]

theorem chain_residual_supported (n : Nat) (c : Clause (Var n))
    (member : c ∈ LocalWitnessRepair.restrict (chain n) none true) :
    ∃ l ∈ c, l ∈ branchKnown (chain n) none true := by
  rw [restrict_chain] at member
  rcases List.mem_cons.mp member with rfl | earlier
  · exact ⟨(some (Fin.last n), true), by simp, chain_fact n (Fin.last n)⟩
  · change c ∈ (List.finRange n).map link at earlier
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp earlier
    have present : (some i.succ, true) ∈ link i := List.mem_cons_of_mem _ (List.mem_cons_self)
    exact ⟨(some i.succ, true), present, chain_fact n i.succ⟩

theorem chain_passes (n : Nat) : audit (chain n) none true = true := by
  apply audit_of_queries
  intro c member
  obtain ⟨l, present, established⟩ := chain_residual_supported n c member
  exact query_of_fact _ _ c l established present

theorem chain_query_zero (n : Nat) (c : Clause (Var n))
    (member : c ∈ LocalWitnessRepair.restrict (chain n) none true) :
    querySweeps (compile (chain n)) (branchKnown (chain n) none true) c = 0 := by
  obtain ⟨l, present, established⟩ := chain_residual_supported n c member
  exact query_of_fact_skips _ _ c l established present

theorem chain_compile_length (n : Nat) : (compile (chain n)).length = 2 * (n + 2) := by
  simp [compile_length, chain, links, start, finish, link, List.map_map,
    Function.comp_def, List.sum_replicate]
  omega

theorem chain_base_rule_visits (n : Nat) :
    let program := compile (chain n)
    let seed : Finset (Literal (Var n)) := {(none, false)}
    sweeps program (heads program \ seed).card seed * program.length ≤ (2 * (n + 2)) ^ 2 := by
  dsimp only
  rw [← chain_compile_length n, pow_two]
  exact Nat.mul_le_mul_right _ (close_sweeps_le_rules _ _)

def hidden : CNF (Fin 4) :=
  [[(0, false), (1, true)],
   [(1, true), (2, false), (3, false)],
   [(1, true), (2, false), (3, true)],
   [(1, true), (2, true), (3, false)],
   [(1, true), (2, true), (3, true)]]

private theorem gate_forced (a : Fin 4 → Bool) (model : hidden.eval a = true) :
    a 1 = true := by
  cases h : a 1 with
  | false => cases x : a 2 <;> cases y : a 3 <;> simp [hidden, h, x, y] at model
  | true => rfl

theorem hidden_safe : LocalWitnessRepair.Safe hidden 0 true := by
  intro a model
  have gate := gate_forced a model
  simp [hidden, LocalWitnessRepair.overwrite, gate]

theorem hidden_both_branches (b : Bool) :
    ∃ a : Fin 4 → Bool, a 0 = b ∧ hidden.eval a = true := by
  refine ⟨fun v => if v = 0 then b else true, by simp, ?_⟩
  simp [hidden]

theorem hidden_fails : audit hidden 0 true = false := by decide

end PropagationChain

#print axioms PropagationChain.chain_fact
#print axioms PropagationChain.chain_passes
#print axioms PropagationChain.chain_query_zero
#print axioms PropagationChain.chain_base_rule_visits
#print axioms PropagationChain.hidden_safe
#print axioms PropagationChain.hidden_both_branches
#print axioms PropagationChain.hidden_fails
