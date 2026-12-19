import ResidualAffineDisjointCoverNative
import ResidualAffineHornLearned

namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encNames)
open TernaryTable (assignment Sample)

def solveWithCoverage (q : Residual) : Option Bool :=
  match AffineClauseVolume.solve q with
  | some b => some b
  | none => solveWithLearning q

theorem solveWithCoverage_exact {q : Residual} {b : Bool} (found : solveWithCoverage q = some b) :
    b = true ↔ residualSAT q := by
  cases covered : AffineClauseVolume.solve q with
  | none => exact solveWithLearning_exact (by simpa only [solveWithCoverage,covered] using found)
  | some v =>
    have equal : v = b := by simpa only [solveWithCoverage,covered,Option.some.injEq] using found
    exact equal ▸ AffineClauseVolume.solve_exact covered

attribute [local irreducible] AffineClauseVolume.solve

theorem solveWithCoverage_poly : ComputableInPolyTime solveWithCoverage encResidual (encOption encBool) := by
  have keep := (optionSome encBool).comp (snd encResidual encBool)
  have machine := optionElimWithInput (body := fun (_ : Residual) v => some v)
    AffineClauseVolume.solve_poly solveWithLearning_poly keep
  exact machine.of_enc_eq (fun q => by unfold solveWithCoverage; cases AffineClauseVolume.solve q <;> rfl)

def evaluateCovered (p : Query × Sample) : Option Bool := solveWithCoverage (conditionInput p)

theorem evaluateCovered_exact {q : Query} {xs : Sample} {b : Bool} (found : evaluateCovered (q,xs) = some b) :
    b = project (original q) q.2 (assignment xs) :=
  Bool.eq_iff_iff.mpr ((solveWithCoverage_exact found).trans (conditionInput_exact q xs))

theorem evaluateCovered_poly : ComputableInPolyTime evaluateCovered encPoint (encOption encBool) :=
  solveWithCoverage_poly.comp conditionInput_poly

def evaluateCNFCovered (p : HornBlock.Query × Sample) : Option Bool := evaluateCovered (extract p.1,p.2)

theorem evaluateCNFCovered_exact {q : HornBlock.Query} {xs : Sample} {b : Bool}
    (found : evaluateCNFCovered (q,xs) = some b) : b = project q.1.eval q.2 (assignment xs) := by
  have same : original (extract q) = q.1.eval := funext (extract_exact q)
  simpa only [same,show (extract q).2 = q.2 from rfl] using evaluateCovered_exact found

theorem evaluateCNFCovered_poly : ComputableInPolyTime evaluateCNFCovered HornBlock.encPoint (encOption encBool) :=
  evaluateCovered_poly.comp ((extract_poly.comp (fst HornBlock.encQuery encNames)).prod (snd HornBlock.encQuery encNames))

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFCovered_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFCovered_poly
