import ResidualTwoTerminalNative

/-! Finish projected binary residuals and pass all other residuals to the exact solver. -/
namespace CanonicalResidual.TwoTerminal

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private def widthOK (w : Nat) (f : CNF Nat) : Bool :=
  f.all fun r => decide (r.length ≤ w)

private theorem widthOK_iff (w : Nat) (f : CNF Nat) :
    widthOK w f = true ↔ ∀ r ∈ f, r.length ≤ w := by
  simp [widthOK,List.all_eq_true]

def finishBinary (f : CNF Nat) : Option Bool :=
  if widthOK 2 f then some (TwoSAT.solve f) else none

theorem finishBinary_poly : ComputableInPolyTime finishBinary encCNF (encOption encBool) :=
  (computableInPolyTime_all_length_le 2).ite
    ((optionSome encBool).comp TwoSAT.computableInPolyTime_solve) (const none)

theorem finishBinary_sound {f : CNF Nat} {b : Bool} (answer : finishBinary f = some b) :
    b = true ↔ f.Satisfiable := by
  cases shape : widthOK 2 f
  · simp [finishBinary,shape] at answer
  · have solved : TwoSAT.solve f = b := by simpa [finishBinary,shape] using answer
    rw [← solved,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
    exact and_iff_right ((widthOK_iff 2 f).mp shape)

def tryBinary (k : Nat) (f : CNF Nat) : Option Bool :=
  if widthOK 3 f then finishBinary (run k f) else some false

theorem tryBinary_poly (k : Nat) : ComputableInPolyTime (tryBinary k) encCNF (encOption encBool) :=
  (computableInPolyTime_all_length_le 3).ite (finishBinary_poly.comp (run_poly k)) (const (some false))

private theorem run_mem_ThreeSAT {f : CNF Nat} (k : Nat) (shape : widthOK 3 f = true) :
    run k f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  have before := (widthOK_iff 3 f).mp shape
  have after := run_width k (by decide : 2 ≤ 3) before
  change ((∀ r ∈ run k f, r.length ≤ 3) ∧ (run k f).Satisfiable) ↔
    ((∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable)
  exact ((and_iff_right after).trans (run_sat k f)).trans (and_iff_right before).symm

theorem tryBinary_sound {k : Nat} {f : CNF Nat} {b : Bool} (answer : tryBinary k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases shape : widthOK 3 f
  · have value : b = false := by simpa [tryBinary,shape,eq_comm] using answer
    have invalid : ¬ f ∈ ThreeSAT := fun h => Bool.noConfusion (shape.symm.trans ((widthOK_iff ..).mpr h.1))
    simp [value,invalid]
  · have result : finishBinary (run k f) = some b := by simpa [tryBinary,shape] using answer
    have before := (widthOK_iff 3 f).mp shape
    change b = true ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
    rw [finishBinary_sound result,run_sat]
    exact (and_iff_right before).symm

theorem tryBinary_declines_iff (k : Nat) (f : CNF Nat) :
    tryBinary k f = none ↔ (∀ r ∈ f, r.length ≤ 3) ∧ ∃ r ∈ run k f, 2 < r.length := by
  cases shape : widthOK 3 f
  · have invalid : ¬ (∀ r ∈ f, r.length ≤ 3) := fun h => Bool.noConfusion (shape.symm.trans ((widthOK_iff ..).mpr h))
    simp [tryBinary,shape,invalid]
  · have before := (widthOK_iff 3 f).mp shape
    cases narrow : widthOK 2 (run k f)
    · have notAll : ¬ (∀ r ∈ run k f, r.length ≤ 2) := fun h =>
        Bool.noConfusion (narrow.symm.trans ((widthOK_iff ..).mpr h))
      have wide : ∃ r ∈ run k f, 2 < r.length := by
        by_contra h
        apply notAll
        intro r hr
        exact Nat.le_of_not_gt (fun exceeds => h ⟨r,hr,exceeds⟩)
      simpa [tryBinary,shape,finishBinary,narrow,wide] using before
    · have after := (widthOK_iff 2 _).mp narrow
      have no : ¬ ∃ r ∈ run k f, 2 < r.length := fun ⟨r,hr,h⟩ => Nat.not_lt_of_ge (after r hr) h
      simp [tryBinary,shape,finishBinary,narrow,no]

def decideWithProjection (k outer cap : Nat) (f : CNF Nat) : Bool :=
  if widthOK 3 f then
    let residual := run k f
    match finishBinary residual with
    | some b => b
    | none => ConsequenceClosure.decideWithClosure outer cap residual
  else false

theorem decideWithProjection_correct (k outer cap : Nat) (f : CNF Nat) :
    decideWithProjection k outer cap f = true ↔ f ∈ ThreeSAT := by
  cases shape : widthOK 3 f
  · simpa [decideWithProjection,tryBinary,shape] using
      (tryBinary_sound (k := k) (f := f) (b := false) (by simp [tryBinary,shape]))
  · cases returned : finishBinary (run k f) with
    | none =>
      simpa only [decideWithProjection,shape,ite_true,returned] using
        (ConsequenceClosure.decideWithClosure_correct outer cap (run k f)).trans (run_mem_ThreeSAT k shape)
    | some b =>
      simpa only [decideWithProjection,shape,ite_true,returned] using
        (tryBinary_sound (k := k) (f := f) (b := b) (by simp [tryBinary,shape,returned]))

end CanonicalResidual.TwoTerminal

#print axioms CanonicalResidual.TwoTerminal.tryBinary_poly
#print axioms CanonicalResidual.TwoTerminal.tryBinary_sound
#print axioms CanonicalResidual.TwoTerminal.decideWithProjection_correct
