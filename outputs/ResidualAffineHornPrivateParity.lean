import ResidualPrivateParityNative
import ResidualAffineHornUnionClosure

namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encNames)
open TernaryTable (Sample assignment)

def solveWithPrivateParity (q : Residual) : Option Bool :=
  match PrivateParity.solve q with
  | some answer => some answer
  | none => solveWithUnionClosure q

theorem solveWithPrivateParity_exact {q : Residual} {b : Bool} (found : solveWithPrivateParity q = some b) :
    b = true ↔ residualSAT q := by
  cases branch : PrivateParity.solve q with
  | none => exact solveWithUnionClosure_exact (by simpa only [solveWithPrivateParity,branch] using found)
  | some v =>
    have eq : v = b := by simpa only [solveWithPrivateParity,branch,Option.some.injEq] using found
    exact eq ▸ PrivateParity.solve_exact branch

theorem solveWithPrivateParity_retains {q : Residual} {b : Bool} (found : solveWithUnionClosure q = some b) :
    solveWithPrivateParity q = some b := by
  cases branch : PrivateParity.solve q with
  | none => simpa only [solveWithPrivateParity,branch] using found
  | some v =>
    have same : v = b := Bool.eq_iff_iff.mpr
      ((PrivateParity.solve_exact branch).trans (solveWithUnionClosure_exact found).symm)
    simp [solveWithPrivateParity,branch,same]

attribute [local irreducible] PrivateParity.solve

theorem solveWithPrivateParity_poly : ComputableInPolyTime solveWithPrivateParity encResidual (encOption encBool) := by
  have keep := (optionSome encBool).comp (snd encResidual encBool)
  have machine := optionElimWithInput (body := fun (_ : Residual) b => some b)
    PrivateParity.solve_poly solveWithUnionClosure_poly keep
  exact machine.of_enc_eq (fun q => by unfold solveWithPrivateParity; cases PrivateParity.solve q <;> rfl)

def evaluatePrivateParity (p : Query × Sample) : Option Bool := solveWithPrivateParity (conditionInput p)

theorem evaluatePrivateParity_exact {q : Query} {xs : Sample} {b : Bool} (found : evaluatePrivateParity (q,xs) = some b) :
    b = project (original q) q.2 (assignment xs) :=
  Bool.eq_iff_iff.mpr ((solveWithPrivateParity_exact found).trans (conditionInput_exact q xs))

theorem evaluatePrivateParity_poly : ComputableInPolyTime evaluatePrivateParity encPoint (encOption encBool) :=
  solveWithPrivateParity_poly.comp conditionInput_poly

def evaluateCNFPrivateParity (p : HornBlock.Query × Sample) : Option Bool := evaluatePrivateParity (extract p.1,p.2)

theorem evaluateCNFPrivateParity_exact {q : HornBlock.Query} {xs : Sample} {b : Bool}
    (found : evaluateCNFPrivateParity (q,xs) = some b) : b = project q.1.eval q.2 (assignment xs) := by
  have same : original (extract q) = q.1.eval := funext (extract_exact q)
  simpa only [same,show (extract q).2 = q.2 from rfl] using evaluatePrivateParity_exact found

theorem evaluateCNFPrivateParity_poly : ComputableInPolyTime evaluateCNFPrivateParity HornBlock.encPoint (encOption encBool) :=
  evaluatePrivateParity_poly.comp ((extract_poly.comp (fst HornBlock.encQuery encNames)).prod (snd HornBlock.encQuery encNames))

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.solveWithPrivateParity_retains
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFPrivateParity_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFPrivateParity_poly
