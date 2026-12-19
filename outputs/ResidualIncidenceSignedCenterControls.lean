import ResidualIncidenceSignedCenterNormalize

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.SignedControls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 1650000

def duplicate : CNF Nat := [[(10,true),(10,true),(30,true)]]

def complement : CNF Nat := [[(10,true),(10,false),(30,true)]]

def distinct : CNF Nat := [[(10,true),(20,false),(30,true)]]

private theorem singleton_width (a b c : Literal Nat) :
    ∀ r ∈ ([ [a,b,c] ] : CNF Nat), r.length ≤ 3 := by
  intro r h
  obtain rfl := List.mem_singleton.mp h
  exact Nat.le_refl 3

theorem duplicate_decides_sat : solveSigned duplicate = some true := by
  have width : ∀ r ∈ duplicate,r.length ≤ 3 := singleton_width (10,true) (10,true) (30,true)
  have accepted : (solveSquareInput (build duplicate)).isSome = true :=
    (signed_decision_exact width).mpr (by intro r hr _; obtain rfl := List.mem_singleton.mp hr; decide +kernel)
  have witness : ∃ a, SquareModel (build duplicate) a :=
    (build_exact _ width).mpr ⟨fun _ => true,by decide +kernel⟩
  rw [solve_signed_exact width]
  cases result : solveSquareInput (build duplicate) with
  | none => simp [result] at accepted
  | some b => rw [(solve_squared_exact result).mpr witness]

theorem complement_abstains_before_normalizing : solveSquareInput (build complement) = none := by
  have width : ∀ r ∈ complement,r.length ≤ 3 := singleton_width (10,true) (10,false) (30,true)
  apply (early_refusal_exact width).mp
  decide +kernel

theorem complement_decides_after_normalizing : solveNormalized complement = some true := by
  have width : ∀ r ∈ complement,r.length ≤ 3 := singleton_width (10,true) (10,false) (30,true)
  have changed : SingletonScope.normalize complement = [] := beq_iff_eq.mp (by decide +kernel)
  have ready := (normalized_decides_exact width).mpr (by simp [changed])
  have sat : complement ∈ ThreeSAT := ⟨width,⟨fun _ => true,by decide +kernel⟩⟩
  cases result : solveNormalized complement with
  | none => simp [result] at ready
  | some b => rw [(normalized_answers_exact result).mpr sat]

theorem distinct_still_abstains : solveNormalized distinct = none := by
  have width : ∀ r ∈ distinct,r.length ≤ 3 := singleton_width (10,true) (20,false) (30,true)
  have unchanged : SingletonScope.normalize distinct = distinct := beq_iff_eq.mp (by decide +kernel)
  have wide : ¬ ∀ r ∈ SingletonScope.normalize distinct, r.length ≤ 2 := by
    rw [unchanged]
    intro h
    have bad := h [(10,true),(20,false),(30,true)] List.mem_cons_self
    contradiction
  cases result : solveNormalized distinct with
  | none => rfl
  | some b => exact (wide ((normalized_decides_exact width).mp (by simp [result]))).elim

#print axioms duplicate_decides_sat
#print axioms complement_abstains_before_normalizing
#print axioms complement_decides_after_normalizing
#print axioms distinct_still_abstains

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.SignedControls
