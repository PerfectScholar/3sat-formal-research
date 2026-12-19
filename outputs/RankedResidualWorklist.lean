import SharedResidualSearch

/-! A depth bound supplies proof-only finite keys for the existing shared worklist. -/
namespace SharedResidualSearch

open AmortizedBitSearch

variable {Q : Type}

private def branchPool (step : Q → Action Q) : Nat → Q → List Q
  | 0, q => [q]
  | fuel + 1, q => q :: (step q).children.flatMap (branchPool step fuel)

private theorem root_mem_pool (step : Q → Action Q) (depth : Nat) (q : Q) :
    q ∈ branchPool step depth q := by cases depth <;> simp [branchPool]

private theorem pool_closed (step : Q → Action Q) (rank : Q → Nat)
    (decreases : ∀ q, ∀ c ∈ (step q).children, rank c < rank q)
    (depth : Nat) (root : Q) (enough : rank root ≤ depth) :
    ∀ q ∈ branchPool step depth root, (step q).children ⊆ branchPool step depth root := by
  induction depth generalizing root with
  | zero =>
    intro q present child used
    have eq := List.mem_singleton.mp present
    subst q
    have smaller := decreases root child used
    omega
  | succ depth ih =>
    intro q present child used
    rw [branchPool, List.mem_cons, List.mem_flatMap] at present ⊢
    rcases present with rfl | ⟨c, hc, reaches⟩
    · exact Or.inr ⟨child, used, root_mem_pool _ _ _⟩
    · have smaller := decreases root c hc
      exact Or.inr ⟨c, hc, ih c (by omega) q reaches used⟩

private theorem pool_length (step : Q → Action Q) (binary : ∀ q, (step q).children.length ≤ 2)
    (depth : Nat) (root : Q) : (branchPool step depth root).length ≤ 2 ^ (depth + 1) - 1 := by
  induction depth generalizing root with
  | zero => simp [branchPool]
  | succ depth ih =>
    have bound (children : List Q) :
        (children.flatMap (branchPool step depth)).length ≤ children.length * (2 ^ (depth + 1) - 1) := by
      induction children with
      | nil => simp
      | cons q rest tail =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        simpa only [Nat.add_comm] using Nat.add_le_add (ih q) tail
    have count := Nat.le_trans (bound (step root).children) (Nat.mul_le_mul_right _ (binary root))
    simp only [branchPool, List.length_cons]
    rw [Nat.pow_succ]
    have positive : 0 < (2 : Nat) ^ (depth + 1) := Nat.pow_pos (by decide)
    omega

theorem solveWithBinaryRank [DecidableEq Q] {step : Q → Action Q} {sat : Q → Prop} {rank : Q → Nat}
    (cert : Certificate step sat rank)
    (decreases : ∀ q, ∀ c ∈ (step q).children, rank c < rank q)
    (binary : ∀ q, (step q).children.length ≤ 2) (root : Q) :
    ∃ b, explore step (2 ^ (rank root + 1)) [] [root] = some b ∧ (b = true ↔ sat root) := by
  let depth := rank root
  apply solveWithKeyBound cert root (branchPool step depth root)
  · exact root_mem_pool _ _ _
  · intro q present children chosen c hc
    apply pool_closed step rank decreases depth root (Nat.le_refl _) q present
    simpa only [chosen, Action.children] using hc
  · exact Nat.le_trans (pool_length step binary depth root) (Nat.sub_le ..)

end SharedResidualSearch

#print axioms SharedResidualSearch.solveWithBinaryRank
