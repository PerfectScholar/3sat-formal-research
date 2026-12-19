import ResidualSemanticPivotFactorNative
import ResidualCNFPinHallNative

/-! Apply the matching trim on shared signs before attempting any single
sign projection. The retained CNF is sent to the existing pivot solver. -/
namespace CanonicalResidual.SemanticPivotFactor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ModThreeDense.MixedMasks.Relative

set_option maxHeartbeats 2700000
set_option maxRecDepth 17100
attribute [local irreducible] ComputableInPolyTime

def trimSigned (f : CNF Nat) : CNF Nat := CNFPinHall.trim (signed f,[])

theorem trimSigned_sat (f : CNF Nat) : (trimSigned f).Satisfiable ↔ f.Satisfiable :=
  (CNFPinHall.trim_sat (signed f,[])).trans ((signed_exact f).trans
    ((DemandSharedSign.job_exact f).trans (DemandFixedImage.encode_exact f)))

theorem trimSigned_poly : ComputableInPolyTime trimSigned encCNF encCNF :=
  CNFPinHall.trim_poly.comp ((CNF.computableInPolyTime_relabel DemandSharedSign.signName_poly).prod
    (const (encOut := encList encNat) []))

def solveWithHall (f : CNF Nat) : Option Bool :=
  if withinThree f then solve (trimSigned f) else some false

theorem solveWithHall_exact {f : CNF Nat} {b : Bool} (hit : solveWithHall f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold solveWithHall at hit
  split at hit
  · rename_i width
    exact (solve_exact hit).trans ((trimSigned_sat f).trans (and_iff_right (withinThree_exact.mp width)).symm)
  · rename_i wide
    obtain rfl := (Option.some.inj hit).symm
    exact iff_of_false Bool.false_ne_true (fun mem => wide (withinThree_exact.mpr mem.1))

theorem solveWithHall_poly : ComputableInPolyTime solveWithHall encCNF (encOption encBool) :=
  withinThree_poly.ite (solve_poly.comp trimSigned_poly) (const (some false))

end CanonicalResidual.SemanticPivotFactor
