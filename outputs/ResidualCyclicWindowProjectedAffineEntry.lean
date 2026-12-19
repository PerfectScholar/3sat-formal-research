import ResidualCyclicWindowProjectedAffineNative
import ResidualCyclicWindowProjectedScopeBoardNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.ProjectedAffine

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open ScopeConsistency (Tables Models)
open BinaryTorsoPath.Mixed (orElse_sound orElse_poly)
open ProjectedScopeBoard (projectionFirst projectionFirst_exact projectionFirst_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

private abbrev F := encCNF
private abbrev N := encNat
private abbrev O := encOption encBool

def directAttempt (f : Formula) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then solveTables (ScopeConsistency.tables f) else none

theorem directAttempt_exact {f : Formula} {b : Bool} (out : directAttempt f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold directAttempt at out
  split at out
  · rename_i well
    have width : ∀ r ∈ f,r.length ≤ 3 :=
      fun r hr => of_decide_eq_true (List.all_eq_true.mp well r hr)
    exact (solveTables_exact (SameScopeTrim.BinaryClosure.tables_small width) out).trans
      (exists_congr (ScopeConsistency.tables_exact width))
  · contradiction

attribute [local irreducible] solveTables ScopeConsistency.tables in
theorem directAttempt_poly : ComputableInPolyTime directAttempt F O :=
  (computableInPolyTime_all_length_le 3).ite (solveTables_poly.comp ScopeConsistency.tables_poly) (const none)

def projectedAttempt (f : Formula) : Option Bool :=
  if (f.all fun r => decide (r.length ≤ 3)) && !(ProjectedScopeBoard.selected f).isEmpty then
    solveTables (ProjectedScopeBoard.board f)
  else none

theorem projectedAttempt_exact {f : Formula} {b : Bool} (out : projectedAttempt f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold projectedAttempt at out
  split at out
  · rename_i well
    have width : ∀ r ∈ f,r.length ≤ 3 :=
      fun r hr => of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp well).1 r hr)
    rw [solveTables_exact (ProjectedScopeBoard.board_small width) out]
    constructor
    · rintro ⟨a,model⟩
      obtain ⟨c,_,hc⟩ := (ProjectedScopeBoard.board_exact width a).mp model
      exact ⟨c,hc⟩
    · rintro ⟨a,ha⟩
      exact ⟨a,(ProjectedScopeBoard.board_exact width a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩
  · contradiction

attribute [local irreducible] solveTables ProjectedScopeBoard.board in
theorem projectedAttempt_poly : ComputableInPolyTime projectedAttempt F O :=
  (bool_and' (computableInPolyTime_all_length_le 3)
    (bool_not.comp ((listIsEmpty' N).comp ProjectedScopeBoard.selected_poly))).ite
      (solveTables_poly.comp ProjectedScopeBoard.board_poly) (const none)

def fallback (f : Formula) : Option Bool :=
  (projectedAttempt (DegreeTwoBatch.settle f)).orElse (fun _ => directAttempt f)

theorem fallback_exact {f : Formula} {b : Bool} (out : fallback f = some b) : b = true ↔ f.Satisfiable :=
  orElse_sound (fun _ h => (projectedAttempt_exact h).trans (DegreeTwoBatch.settle_sat f))
    (fun _ => directAttempt_exact) out

attribute [local irreducible] directAttempt projectedAttempt DegreeTwoBatch.settle in
theorem fallback_poly : ComputableInPolyTime fallback F O :=
  orElse_poly (projectedAttempt_poly.comp DegreeTwoBatch.settle_poly) directAttempt_poly

def solve (f : Formula) : Option Bool :=
  (ProjectedScopeBoard.solve f).orElse (fun _ => fallback f)

theorem solve_exact {f : Formula} {b : Bool} (out : solve f = some b) : b = true ↔ f.Satisfiable :=
  orElse_sound (fun _ => ProjectedScopeBoard.solve_exact) (fun _ => fallback_exact) out

attribute [local irreducible] ProjectedScopeBoard.solve fallback in
theorem solve_poly : ComputableInPolyTime solve F O :=
  orElse_poly ProjectedScopeBoard.solve_poly fallback_poly

def affineFirst (d : Nat) (q : CopyQuery) : Option Bool :=
  if wireDistinct q then
    (solve (wireQuotient q)).orElse (fun _ => projectionFirst d q)
  else none

theorem affineFirst_exact {d : Nat} {q : CopyQuery} {b : Bool} (out : affineFirst d q = some b) :
    b = true ↔ (wiredFormula q).Satisfiable := by
  unfold affineFirst at out
  split at out
  · rename_i distinct
    exact orElse_sound (fun _ h => (solve_exact h).trans (wireQuotient_exact ((wireDistinct_exact q).mp distinct)))
      (fun _ => projectionFirst_exact) out
  · contradiction

attribute [local irreducible] solve projectionFirst in
theorem affineFirst_poly (d : Nat) : ComputableInPolyTime (affineFirst d) encCopyQuery O :=
  wireDistinct_poly.ite (orElse_poly (solve_poly.comp wireQuotient_poly) (projectionFirst_poly d)) (const none)

theorem affineFirst_retains {d : Nat} {q : CopyQuery} {b : Bool} (old : projectionFirst d q = some b) :
    affineFirst d q = some b := by
  by_cases distinct : wireDistinct q = true
  · cases fast : solve (wireQuotient q) with
    | none => simp [affineFirst,distinct,fast,old]
    | some c =>
      have found : affineFirst d q = some c := by simp [affineFirst,distinct,fast]
      have same : c = b := Bool.eq_iff_iff.mpr ((affineFirst_exact found).trans (projectionFirst_exact old).symm)
      exact same ▸ found
  · simp [projectionFirst,distinct] at old

#print axioms directAttempt_exact
#print axioms projectedAttempt_exact
#print axioms solve_exact
#print axioms solve_poly
#print axioms affineFirst_exact
#print axioms affineFirst_poly
#print axioms affineFirst_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.ProjectedAffine
