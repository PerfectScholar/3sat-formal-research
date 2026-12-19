import ResidualRelativeAffineUnionNative
import ResidualAffineHornSwitches

namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encNames)
open TernaryTable (Sample assignment)

def solveWithUnions (q : Residual) : Option Bool :=
  match SharedXORFactors.AffineUnion.solveQuery q with
  | some answer => some answer
  | none => solveWithSwitches q

theorem solveWithUnions_exact {q : Residual} {b : Bool} (found : solveWithUnions q = some b) :
    b = true ↔ residualSAT q := by
  cases branch : SharedXORFactors.AffineUnion.solveQuery q with
  | none => exact solveWithSwitches_exact (by simpa only [solveWithUnions,branch] using found)
  | some v =>
    have eq : v = b := by simpa only [solveWithUnions,branch,Option.some.injEq] using found
    exact eq ▸ SharedXORFactors.AffineUnion.solveQuery_exact branch

theorem solveWithUnions_retains {q : Residual} {b : Bool} (found : solveWithSwitches q = some b) :
    solveWithUnions q = some b := by
  cases branch : SharedXORFactors.AffineUnion.solveQuery q with
  | none => simpa only [solveWithUnions,branch] using found
  | some v =>
    have same : v = b := Bool.eq_iff_iff.mpr
      ((SharedXORFactors.AffineUnion.solveQuery_exact branch).trans (solveWithSwitches_exact found).symm)
    simp [solveWithUnions,branch,same]

attribute [local irreducible] SharedXORFactors.AffineUnion.solveQuery

theorem solveWithUnions_poly : ComputableInPolyTime solveWithUnions encResidual (encOption encBool) := by
  have keep := (optionSome encBool).comp (snd encResidual encBool)
  have machine := optionElimWithInput (body := fun (_ : Residual) b => some b)
    SharedXORFactors.AffineUnion.solveQuery_poly solveWithSwitches_poly keep
  exact machine.of_enc_eq (fun q => by unfold solveWithUnions; cases SharedXORFactors.AffineUnion.solveQuery q <;> rfl)

def evaluateUnions (p : Query × Sample) : Option Bool := solveWithUnions (conditionInput p)

theorem evaluateUnions_exact {q : Query} {xs : Sample} {b : Bool} (found : evaluateUnions (q,xs) = some b) :
    b = project (original q) q.2 (assignment xs) :=
  Bool.eq_iff_iff.mpr ((solveWithUnions_exact found).trans (conditionInput_exact q xs))

theorem evaluateUnions_poly : ComputableInPolyTime evaluateUnions encPoint (encOption encBool) :=
  solveWithUnions_poly.comp conditionInput_poly

def evaluateCNFUnions (p : HornBlock.Query × Sample) : Option Bool := evaluateUnions (extract p.1,p.2)

theorem evaluateCNFUnions_exact {q : HornBlock.Query} {xs : Sample} {b : Bool}
    (found : evaluateCNFUnions (q,xs) = some b) : b = project q.1.eval q.2 (assignment xs) := by
  have same : original (extract q) = q.1.eval := funext (extract_exact q)
  simpa only [same,show (extract q).2 = q.2 from rfl] using evaluateUnions_exact found

theorem evaluateCNFUnions_poly : ComputableInPolyTime evaluateCNFUnions HornBlock.encPoint (encOption encBool) :=
  evaluateUnions_poly.comp ((extract_poly.comp (fst HornBlock.encQuery encNames)).prod (snd HornBlock.encQuery encNames))

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.solveWithUnions_retains
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFUnions_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFUnions_poly
