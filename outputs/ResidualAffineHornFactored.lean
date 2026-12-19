import ResidualSharedXORPropagationNative
import ResidualAffineHornPropagated

namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encNames)
open TernaryTable (Sample assignment)

def solveWithFactored (q : Residual) : Option Bool :=
  match SharedXORFactors.Propagation.solveQuery q with
  | some b => some b
  | none => solveWithPropagation q

theorem solveWithFactored_exact {q : Residual} {b : Bool} (found : solveWithFactored q = some b) :
    b = true ↔ residualSAT q := by
  cases h : SharedXORFactors.Propagation.solveQuery q with
  | none => exact solveWithPropagation_exact (by simpa only [solveWithFactored,h] using found)
  | some v =>
    have eq : v = b := by simpa only [solveWithFactored,h,Option.some.injEq] using found
    exact eq ▸ SharedXORFactors.Propagation.solveQuery_exact h

theorem solveWithFactored_retains {q : Residual} {b : Bool} (found : solveWithPropagation q = some b) :
    solveWithFactored q = some b := by
  cases h : SharedXORFactors.Propagation.solveQuery q with
  | none => simpa only [solveWithFactored,h] using found
  | some v =>
    have same : v = b := Bool.eq_iff_iff.mpr
      ((SharedXORFactors.Propagation.solveQuery_exact h).trans (solveWithPropagation_exact found).symm)
    simp [solveWithFactored,h,same]

attribute [local irreducible] SharedXORFactors.Propagation.solveQuery

theorem solveWithFactored_poly : ComputableInPolyTime solveWithFactored encResidual (encOption encBool) := by
  have keep := (optionSome encBool).comp (snd encResidual encBool)
  have machine := optionElimWithInput (body := fun (_ : Residual) v => some v)
    SharedXORFactors.Propagation.solveQuery_poly solveWithPropagation_poly keep
  exact machine.of_enc_eq (fun q => by unfold solveWithFactored; cases SharedXORFactors.Propagation.solveQuery q <;> rfl)

def evaluateFactored (p : Query × Sample) : Option Bool := solveWithFactored (conditionInput p)

theorem evaluateFactored_exact {q : Query} {xs : Sample} {b : Bool} (found : evaluateFactored (q,xs) = some b) :
    b = project (original q) q.2 (assignment xs) :=
  Bool.eq_iff_iff.mpr ((solveWithFactored_exact found).trans (conditionInput_exact q xs))

theorem evaluateFactored_poly : ComputableInPolyTime evaluateFactored encPoint (encOption encBool) :=
  solveWithFactored_poly.comp conditionInput_poly

def evaluateCNFFactored (p : HornBlock.Query × Sample) : Option Bool := evaluateFactored (extract p.1,p.2)

theorem evaluateCNFFactored_exact {q : HornBlock.Query} {xs : Sample} {b : Bool}
    (found : evaluateCNFFactored (q,xs) = some b) : b = project q.1.eval q.2 (assignment xs) := by
  have same : original (extract q) = q.1.eval := funext (extract_exact q)
  simpa only [same,show (extract q).2 = q.2 from rfl] using evaluateFactored_exact found

theorem evaluateCNFFactored_poly : ComputableInPolyTime evaluateCNFFactored HornBlock.encPoint (encOption encBool) :=
  evaluateFactored_poly.comp ((extract_poly.comp (fst HornBlock.encQuery encNames)).prod (snd HornBlock.encQuery encNames))

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.solveWithFactored_retains
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFFactored_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFFactored_poly
