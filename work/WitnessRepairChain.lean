import LocalWitnessRepair

/-! Arbitrarily many antecedent clauses can be necessary for one safe overwrite. -/
namespace WitnessRepairChain

open Cslib.Logic.PL LocalWitnessRepair

abbrev Var (n : Nat) := Option (Fin (n + 1))

def start (n : Nat) : Clause (Var n) := [(none, true), (some 0, true)]
def finish (n : Nat) : Clause (Var n) := [(none, false), (some (Fin.last n), true)]
def link {n : Nat} (i : Fin n) : Clause (Var n) :=
  [(some i.castSucc, false), (some i.succ, true)]

def links (n : Nat) : CNF (Var n) := (List.finRange n).map link
def chain (n : Nat) : CNF (Var n) := start n :: finish n :: links n

theorem chain_safe (n : Nat) : Safe (chain n) none true := by
  intro a sat
  have original := (CNF.eval_eq_true_iff _ _).mp sat
  have atEnd : a (some (Fin.last n)) = true := by
    cases hx : a none
    · have first : a (some 0) = true := by
        simpa [start, hx] using original (start n) (by simp [chain])
      have forced : ∀ j (bound : j < n + 1), a (some ⟨j, bound⟩) = true := by
        intro j
        induction j with
        | zero => intro _; exact first
        | succ j ih =>
          intro bound
          let i : Fin n := ⟨j, by omega⟩
          have lp : link i ∈ chain n := by
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
          have prev : a (some i.castSucc) = true := ih (by omega)
          have jump : (⟨j + 1, bound⟩ : Fin (n + 1)) = i.succ := Fin.ext rfl
          rw [jump]
          simpa [link, prev] using original (link i) lp
      exact forced n (by omega)
    · simpa [finish, hx] using original (finish n) (by simp [chain])
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c hc
  simp only [chain, List.mem_cons] at hc
  rcases hc with rfl | rfl | tail
  · simp [start, overwrite]
  · simp [finish, overwrite, atEnd]
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp tail
    simpa [link, overwrite] using original (link i) (by
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail))

def cutAssignment {n : Nat} (k : Nat) : Var n → Bool
  | none => false
  | some j => decide (j.val < k)

private theorem cut_start (n k : Nat) :
    Clause.eval (cutAssignment k) (start n) = true ↔ k ≠ 0 := by
  simp [cutAssignment, start, Nat.pos_iff_ne_zero]

private theorem cut_link {n : Nat} (k : Nat) (i : Fin n) :
    Clause.eval (cutAssignment k) (link i) = true ↔ k ≠ i.val + 1 := by
  simp [cutAssignment, link, Bool.or_eq_true]
  omega

private theorem cut_fails {n : Nat} (p : CNF (Var n))
    (safe : LocalSafe p (finish n) none true) (k : Nat) (bound : k ≤ n) :
    p.eval (cutAssignment k) ≠ true := by
  intro sat
  have preserved := safe (cutAssignment k) sat (by simp [finish, cutAssignment])
  simp [finish, cutAssignment, overwrite, Nat.not_lt.mpr bound] at preserved

private theorem cut_passes {n : Nat} (p : CNF (Var n)) (hp : p ⊆ chain n) (k : Nat)
    (starts : start n ∈ p → k ≠ 0) (steps : ∀ i : Fin n, link i ∈ p → k ≠ i.val + 1) :
    p.eval (cutAssignment k) = true := by
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c hc
  have member := hp hc
  simp only [chain, List.mem_cons] at member
  rcases member with rfl | rfl | tail
  · exact (cut_start n k).mpr (starts hc)
  · simp [finish, cutAssignment]
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp tail
    exact (cut_link k i).mpr (steps i hc)

theorem needed_support {n : Nat} (p : CNF (Var n)) (subset : p ⊆ chain n)
    (verified : LocalSafe p (finish n) none true) :
    start n :: links n ⊆ p := by
  intro c member
  rcases List.mem_cons.mp member with rfl | inLinks
  · by_contra missing
    apply cut_fails p verified 0 (by omega)
    exact cut_passes p subset 0 (fun h => (missing h).elim) (fun i _ => by omega)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp inLinks
    by_contra missing
    apply cut_fails p verified (i.val + 1) (by have := i.isLt; omega)
    apply cut_passes p subset (i.val + 1) (fun _ => by omega)
    intro j hj equal
    have same : i = j := Fin.ext (by omega)
    exact missing (same.symm ▸ hj)

private def firstVar {n : Nat} (c : Clause (Var n)) : Option (Var n) :=
  c.head?.map Prod.fst

private theorem support_nodup (n : Nat) : (start n :: links n).Nodup := by
  have injective : Function.Injective (link (n := n)) := by
    intro i j equal
    have first := congrArg firstVar equal
    simpa [firstVar, link, Fin.castSucc_inj] using first
  refine List.nodup_cons.mpr ⟨?_, (List.nodup_finRange n).map injective⟩
  intro present
  obtain ⟨i, _, equal⟩ := List.mem_map.mp present
  have first := congrArg firstVar equal
  simp [firstVar, link, start] at first

theorem minimum_support {n : Nat} (p : CNF (Var n)) (subset : p ⊆ chain n)
    (verified : LocalSafe p (finish n) none true) :
    n + 1 ≤ p.length := by
  simpa [links] using (support_nodup n).length_le_of_subset (needed_support p subset verified)

theorem smaller_budget_fails (n r : Nat) (small : r < n + 1) :
    discover (chain n) none true r = false := by
  cases h : discover (chain n) none true r
  · rfl
  · obtain ⟨p, subset, size, pass⟩ := (discover_iff _ _ _ _).mp h (finish n) (by simp [chain])
    exact ((Nat.not_le_of_gt small) ((minimum_support p subset pass).trans size)).elim

theorem exact_budget_passes (n : Nat) : discover (chain n) none true (n + 1) = true := by
  apply (discover_iff _ _ _ _).mpr
  intro c member
  simp only [chain, List.mem_cons] at member
  rcases member with rfl | rfl | tail
  · refine ⟨[], List.nil_subset _, by simp, ?_⟩
    intro a _ _
    simp [overwrite, start]
  · refine ⟨start n :: links n, ?_, by simp [links], ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | here
      · simp [chain]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ here)
    · intro a premises input
      apply (CNF.eval_eq_true_iff _ _).mp (chain_safe n a ?_) _ (by simp [chain])
      have facts := (CNF.eval_eq_true_iff _ _).mp premises
      apply (CNF.eval_eq_true_iff _ _).mpr
      intro c present
      simp only [chain, List.mem_cons] at present
      rcases present with rfl | rfl | here
      · exact facts _ (by simp)
      · exact input
      · exact facts _ (List.mem_cons_of_mem _ here)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp tail
    refine ⟨[], List.nil_subset _, by simp, ?_⟩
    intro a _ sat
    simpa [overwrite, link] using sat

end WitnessRepairChain

#print axioms WitnessRepairChain.chain_safe
#print axioms WitnessRepairChain.minimum_support
#print axioms WitnessRepairChain.smaller_budget_fails
#print axioms WitnessRepairChain.exact_budget_passes
