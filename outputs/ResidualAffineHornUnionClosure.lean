import ResidualAffineUnionClosureNative
import ResidualAffineHornUnions

namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encNames)
open TernaryTable (Sample assignment)

def solveWithUnionClosure (q : Residual) : Option Bool :=
  match SharedXORFactors.AffineUnion.Closure.solveQuery q with
  | some answer => some answer
  | none => solveWithUnions q

theorem solveWithUnionClosure_exact {q : Residual} {b : Bool} (found : solveWithUnionClosure q = some b) :
    b = true ↔ residualSAT q := by
  cases branch : SharedXORFactors.AffineUnion.Closure.solveQuery q with
  | none => exact solveWithUnions_exact (by simpa only [solveWithUnionClosure,branch] using found)
  | some v =>
    have eq : v = b := by simpa only [solveWithUnionClosure,branch,Option.some.injEq] using found
    exact eq ▸ SharedXORFactors.AffineUnion.Closure.solveQuery_exact branch

theorem solveWithUnionClosure_retains {q : Residual} {b : Bool} (found : solveWithUnions q = some b) :
    solveWithUnionClosure q = some b := by
  cases branch : SharedXORFactors.AffineUnion.Closure.solveQuery q with
  | none => simpa only [solveWithUnionClosure,branch] using found
  | some v =>
    have same : v = b := Bool.eq_iff_iff.mpr
      ((SharedXORFactors.AffineUnion.Closure.solveQuery_exact branch).trans (solveWithUnions_exact found).symm)
    simp [solveWithUnionClosure,branch,same]

attribute [local irreducible] SharedXORFactors.AffineUnion.Closure.solveQuery

theorem solveWithUnionClosure_poly : ComputableInPolyTime solveWithUnionClosure encResidual (encOption encBool) := by
  have keep := (optionSome encBool).comp (snd encResidual encBool)
  have machine := optionElimWithInput (body := fun (_ : Residual) b => some b)
    SharedXORFactors.AffineUnion.Closure.solveQuery_poly solveWithUnions_poly keep
  exact machine.of_enc_eq (fun q => by unfold solveWithUnionClosure; cases SharedXORFactors.AffineUnion.Closure.solveQuery q <;> rfl)

def evaluateUnionClosure (p : Query × Sample) : Option Bool := solveWithUnionClosure (conditionInput p)

theorem evaluateUnionClosure_exact {q : Query} {xs : Sample} {b : Bool} (found : evaluateUnionClosure (q,xs) = some b) :
    b = project (original q) q.2 (assignment xs) :=
  Bool.eq_iff_iff.mpr ((solveWithUnionClosure_exact found).trans (conditionInput_exact q xs))

theorem evaluateUnionClosure_poly : ComputableInPolyTime evaluateUnionClosure encPoint (encOption encBool) :=
  solveWithUnionClosure_poly.comp conditionInput_poly

def evaluateCNFUnionClosure (p : HornBlock.Query × Sample) : Option Bool := evaluateUnionClosure (extract p.1,p.2)

theorem evaluateCNFUnionClosure_exact {q : HornBlock.Query} {xs : Sample} {b : Bool}
    (found : evaluateCNFUnionClosure (q,xs) = some b) : b = project q.1.eval q.2 (assignment xs) := by
  have same : original (extract q) = q.1.eval := funext (extract_exact q)
  simpa only [same,show (extract q).2 = q.2 from rfl] using evaluateUnionClosure_exact found

theorem evaluateCNFUnionClosure_poly : ComputableInPolyTime evaluateCNFUnionClosure HornBlock.encPoint (encOption encBool) :=
  evaluateUnionClosure_poly.comp ((extract_poly.comp (fst HornBlock.encQuery encNames)).prod (snd HornBlock.encQuery encNames))

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.solveWithUnionClosure_retains
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFUnionClosure_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFUnionClosure_poly
