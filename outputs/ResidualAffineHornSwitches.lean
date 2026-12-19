import ResidualSharedXORTwoSATNative
import ResidualAffineHornFactored

namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encNames)
open TernaryTable (Sample assignment)

def solveWithSwitches (q : Residual) : Option Bool :=
  match SharedXORFactors.Binary.solveQuery q with
  | some answer => some answer
  | none => solveWithFactored q

theorem solveWithSwitches_exact {q : Residual} {b : Bool} (found : solveWithSwitches q = some b) :
    b = true ↔ residualSAT q := by
  cases branch : SharedXORFactors.Binary.solveQuery q with
  | none => exact solveWithFactored_exact (by simpa only [solveWithSwitches,branch] using found)
  | some v =>
    have eq : v = b := by simpa only [solveWithSwitches,branch,Option.some.injEq] using found
    exact eq ▸ SharedXORFactors.Binary.solveQuery_exact branch

theorem solveWithSwitches_retains {q : Residual} {b : Bool} (found : solveWithFactored q = some b) :
    solveWithSwitches q = some b := by
  cases branch : SharedXORFactors.Binary.solveQuery q with
  | none => simpa only [solveWithSwitches,branch] using found
  | some v =>
    have same : v = b := Bool.eq_iff_iff.mpr
      ((SharedXORFactors.Binary.solveQuery_exact branch).trans (solveWithFactored_exact found).symm)
    simp [solveWithSwitches,branch,same]

attribute [local irreducible] SharedXORFactors.Binary.solveQuery

theorem solveWithSwitches_poly : ComputableInPolyTime solveWithSwitches encResidual (encOption encBool) := by
  have keep := (optionSome encBool).comp (snd encResidual encBool)
  have machine := optionElimWithInput (body := fun (_ : Residual) b => some b)
    SharedXORFactors.Binary.solveQuery_poly solveWithFactored_poly keep
  exact machine.of_enc_eq (fun q => by unfold solveWithSwitches; cases SharedXORFactors.Binary.solveQuery q <;> rfl)

def evaluateSwitches (p : Query × Sample) : Option Bool := solveWithSwitches (conditionInput p)

theorem evaluateSwitches_exact {q : Query} {xs : Sample} {b : Bool} (found : evaluateSwitches (q,xs) = some b) :
    b = project (original q) q.2 (assignment xs) :=
  Bool.eq_iff_iff.mpr ((solveWithSwitches_exact found).trans (conditionInput_exact q xs))

theorem evaluateSwitches_poly : ComputableInPolyTime evaluateSwitches encPoint (encOption encBool) :=
  solveWithSwitches_poly.comp conditionInput_poly

def evaluateCNFSwitches (p : HornBlock.Query × Sample) : Option Bool := evaluateSwitches (extract p.1,p.2)

theorem evaluateCNFSwitches_exact {q : HornBlock.Query} {xs : Sample} {b : Bool}
    (found : evaluateCNFSwitches (q,xs) = some b) : b = project q.1.eval q.2 (assignment xs) := by
  have same : original (extract q) = q.1.eval := funext (extract_exact q)
  simpa only [same,show (extract q).2 = q.2 from rfl] using evaluateSwitches_exact found

theorem evaluateCNFSwitches_poly : ComputableInPolyTime evaluateCNFSwitches HornBlock.encPoint (encOption encBool) :=
  evaluateSwitches_poly.comp ((extract_poly.comp (fst HornBlock.encQuery encNames)).prod (snd HornBlock.encQuery encNames))

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.solveWithSwitches_retains
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFSwitches_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFSwitches_poly
