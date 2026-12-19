import ResidualUnitCutWidthFeedback
import ResidualQuarticUnitResolutionControls

/-! Adaptive pin budgets on the extended pigeonhole formulas. -/
namespace CanonicalResidual.UnitCutWidth

open Cslib.Logic.PL
open CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls
  (pigeonhole pigeonhole_width pigeonhole_unsat refutable_of_relabel)

set_option maxHeartbeats 400000

theorem pigeonhole_holes_le_width {m n w : Nat} (proof : (pigeonhole m n).RefutableInWidth w) : n ≤ w :=
  CNF.le_of_refutableInWidth_pigeonholeExt (refutable_of_relabel Encodable.encode_injective proof)

theorem pigeonhole_cut_barrier {m n k : Nat} {g : CNF Nat} (wide : feedbackWidth k < n)
    (path : Scheduled k (pigeonhole m n) g) : cutReject g [] = false :=
  Bool.eq_false_of_not_eq_true fun hit =>
    (Nat.not_le.mpr wide) (pigeonhole_holes_le_width (path.refutes (pigeonhole_width m n) hit))

theorem pigeonhole_pins_required {m n k : Nat} {g : CNF Nat} (large : 5 ≤ n)
    (path : Scheduled k (pigeonhole m n) g) (hit : cutReject g [] = true) : n + 1 ≤ 2 * k := by
  have necessary := pigeonhole_holes_le_width (path.refutes (pigeonhole_width m n) hit)
  have three : 3 ≤ k := by
    by_contra! below
    unfold feedbackWidth at necessary
    omega
  rw [feedbackWidth_of_large three] at necessary
  omega

theorem fixed_cap_obstruction (k : Nat) :
    ∃ f : CNF Nat, (∀ r ∈ f,r.length ≤ 3) ∧ ¬ f.Satisfiable ∧
      ∀ g, Scheduled k f g → cutReject g [] = false := by
  let n := feedbackWidth k + 1
  exact ⟨pigeonhole (n+1) n,pigeonhole_width (n+1) n,pigeonhole_unsat (Nat.lt_succ_self _),
    fun _ path => pigeonhole_cut_barrier (Nat.lt_succ_self _) path⟩

theorem seven_pigeons_six_holes_requires_four_pins {k : Nat} {g : CNF Nat}
    (path : Scheduled k (pigeonhole 7 6) g) (hit : cutReject g [] = true) : 4 ≤ k := by
  have lower := pigeonhole_pins_required (by decide) path hit
  omega

theorem full_sign_table_lower {k : Nat} (table : List (Fin k → Bool)) (full : ∀ sign, sign ∈ table) :
    2 ^ k ≤ table.length := by
  classical
  have all : table.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun sign => List.mem_toFinset.mpr (full sign)
  have bound := List.toFinset_card_le table
  rw [all,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at bound
  exact bound

theorem pigeonhole_full_sign_table_lower {m n k : Nat} {g : CNF Nat} (large : 5 ≤ n)
    (path : Scheduled k (pigeonhole m n) g) (hit : cutReject g [] = true)
    (table : List (Fin k → Bool)) (full : ∀ sign, sign ∈ table) :
    2 ^ ((n + 2) / 2) ≤ table.length := by
  have required := pigeonhole_pins_required large path hit
  have lower : (n + 2) / 2 ≤ k := by omega
  exact (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) lower).trans (full_sign_table_lower table full)

end CanonicalResidual.UnitCutWidth
