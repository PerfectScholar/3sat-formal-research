import ResidualAffineCollectiveFusionNative
import ResidualAffineHornFused

namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encNames)
open TernaryTable (Sample assignment)

def solveWithCollective (q : Residual) : Option Bool :=
  match AffineCollectiveFusion.solve q with
  | some b => some b
  | none => solveWithFusion q

theorem solveWithCollective_exact {q : Residual} {b : Bool} (found : solveWithCollective q = some b) :
    b = true ↔ residualSAT q := by
  cases checked : AffineCollectiveFusion.solve q with
  | none => exact solveWithFusion_exact (by simpa only [solveWithCollective,checked] using found)
  | some v =>
    have same : v = b := by simpa only [solveWithCollective,checked,Option.some.injEq] using found
    exact same ▸ AffineCollectiveFusion.solve_exact checked

theorem solveWithCollective_retains {q : Residual} {b : Bool} (found : solveWithFusion q = some b) :
    solveWithCollective q = some b := by
  cases checked : AffineCollectiveFusion.solve q with
  | none => simpa only [solveWithCollective,checked] using found
  | some v =>
    have same : v = b := Bool.eq_iff_iff.mpr
      ((AffineCollectiveFusion.solve_exact checked).trans (solveWithFusion_exact found).symm)
    simp [solveWithCollective,checked,same]

attribute [local irreducible] AffineCollectiveFusion.solve

theorem solveWithCollective_poly : ComputableInPolyTime solveWithCollective encResidual (encOption encBool) := by
  have keep := (optionSome encBool).comp (snd encResidual encBool)
  have machine := optionElimWithInput (body := fun (_ : Residual) v => some v)
    AffineCollectiveFusion.solve_poly solveWithFusion_poly keep
  exact machine.of_enc_eq (fun q => by unfold solveWithCollective; cases AffineCollectiveFusion.solve q <;> rfl)

def evaluateCollective (p : Query × Sample) : Option Bool := solveWithCollective (conditionInput p)

theorem evaluateCollective_exact {q : Query} {xs : Sample} {b : Bool} (found : evaluateCollective (q,xs) = some b) :
    b = project (original q) q.2 (assignment xs) :=
  Bool.eq_iff_iff.mpr ((solveWithCollective_exact found).trans (conditionInput_exact q xs))

theorem evaluateCollective_poly : ComputableInPolyTime evaluateCollective encPoint (encOption encBool) :=
  solveWithCollective_poly.comp conditionInput_poly

def evaluateCNFCollective (p : HornBlock.Query × Sample) : Option Bool := evaluateCollective (extract p.1,p.2)

theorem evaluateCNFCollective_exact {q : HornBlock.Query} {xs : Sample} {b : Bool}
    (found : evaluateCNFCollective (q,xs) = some b) : b = project q.1.eval q.2 (assignment xs) := by
  have same : original (extract q) = q.1.eval := funext (extract_exact q)
  simpa only [same,show (extract q).2 = q.2 from rfl] using evaluateCollective_exact found

theorem evaluateCNFCollective_poly : ComputableInPolyTime evaluateCNFCollective HornBlock.encPoint (encOption encBool) :=
  evaluateCollective_poly.comp ((extract_poly.comp (fst HornBlock.encQuery encNames)).prod (snd HornBlock.encQuery encNames))

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.solveWithCollective_retains
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFCollective_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFCollective_poly
