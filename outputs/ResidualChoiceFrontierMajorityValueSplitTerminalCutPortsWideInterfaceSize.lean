import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsWideInterface
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide

abbrev Normalized (k : Nat) := {v : Phase (k+1) // v 0 = false}

/-- A false first bit chooses exactly one phase in each complement pair. -/
def normalizedEquiv (k : Nat) : Normalized k ≃ Phase k where
  toFun v := fun i => v.val i.succ
  invFun w := ⟨Fin.cons false w,by simp⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using v.property.symm
    · simp
  right_inv w := by funext i; simp

theorem normalized_card (k : Nat) :
    (Finset.univ.filter (fun v : Phase (k+1) => v 0 = false)).card = 2^k := by
  classical
  rw [← Fintype.card_subtype (fun v : Phase (k+1) => v 0 = false)]
  rw [Fintype.card_congr (normalizedEquiv k)]
  simp

theorem rejectedAt_bound (k : Nat) (accepts : Phase (k+1) → Bool)
    (zero : accepts (fun _ => false) = true) :
    (rejectedAt 0 accepts).length ≤ 2^k-1 := by
  classical
  let alternatives := Finset.univ.filter (fun v : Phase (k+1) => v 0 = false)
  let uniform : Phase (k+1) := fun _ => false
  have uniformIn : uniform ∈ alternatives := by simp [uniform,alternatives]
  have bounded :
      (Finset.univ.filter fun v : Phase (k+1) => v 0 = false ∧ accepts v = false) ⊆ alternatives.erase uniform := by
    intro v used
    obtain ⟨_,first,no⟩ := Finset.mem_filter.mp used
    have nonconstant : v ≠ uniform := fun e => Bool.noConfusion (zero.symm.trans (e ▸ no))
    exact Finset.mem_erase.mpr ⟨nonconstant,by simp [alternatives,first]⟩
  have sizes := Finset.card_le_card bounded
  rw [Finset.card_erase_of_mem uniformIn,show alternatives.card = 2^k from normalized_card k] at sizes
  simpa [rejectedAt] using sizes

theorem normalized_compile_count (k : Nat) (accepts : Phase (k+1) → Bool)
    (zero : accepts (fun _ => false) = true) :
    (compile (rejectedAt 0 accepts)).length ≤ (k+1)*(2^k-1) :=
  (compile_count _).trans (Nat.mul_le_mul_left _ (rejectedAt_bound k accepts zero))

theorem compile_names {k : Nat} {rejected : List (Phase k)}
    (proper : ∀ v ∈ rejected, v ≠ (fun _ => false) ∧ v ≠ (fun _ => true)) :
    ∀ r ∈ compile rejected, ∀ x ∈ Pivot.rowNames r, x < k+(k+1)*rejected.length := by
  have bounds (c : Cut) (used : c ∈ rejected.map cut) : Within k c := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact cut_within (proper v hv).1 (proper v hv).2
  have sum : ((rejected.map cut).map nameBudget).sum = (k+1)*rejected.length := by
    clear proper bounds
    have slots (v : Phase k) : nameBudget (cut v) = k+1 := by
      unfold nameBudget
      have count := cut_count v
      omega
    induction rejected with
    | nil => simp
    | cons v rest ih =>
      simp only [List.map_cons,List.sum_cons,slots,List.length_cons]
      rw [ih,Nat.mul_succ,Nat.add_comm]
  intro r hr x hx
  have small := blocks_names k (rejected.map cut) bounds r hr x hx
  rwa [sum] at small

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide
