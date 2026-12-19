import ResidualAffineClauseLearningNative
import ResidualAffineHornRecovered

namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encNames encSystem)
open TernaryTable (assignment Sample)

def enrichResidual (q : Residual) : Residual := (AffineClauseLearning.enrich q,q.2)

theorem enrichResidual_exact (q : Residual) : residualSAT (enrichResidual q) ↔ residualSAT q :=
  exists_congr (AffineClauseLearning.enrich_exact q)

private theorem enrichResidual_poly : ComputableInPolyTime enrichResidual encResidual encResidual :=
  AffineClauseLearning.enrich_poly.prod (snd encSystem encCNF)

def solveWithLearning (q : Residual) : Option Bool :=
  match solveResidual q with
  | some b => some b
  | none => solveResidual (enrichResidual q)

theorem retains_prior {q : Residual} {b : Bool} (found : solveResidual q = some b) :
    solveWithLearning q = some b := by
  simp [solveWithLearning,found]

theorem solveWithLearning_exact {q : Residual} {b : Bool} (found : solveWithLearning q = some b) :
    b = true ↔ residualSAT q := by
  cases prior : solveResidual q with
  | none =>
    have enriched : solveResidual (enrichResidual q) = some b := by
      simpa [solveWithLearning,prior] using found
    exact (solveResidual_exact enriched).trans (enrichResidual_exact q)
  | some value =>
    have same : value = b := by simpa [solveWithLearning,prior] using found
    exact same ▸ solveResidual_exact prior

attribute [local irreducible] solveResidual

theorem solveWithLearning_poly : ComputableInPolyTime solveWithLearning encResidual (encOption encBool) := by
  have fallback := solveResidual_poly.comp enrichResidual_poly
  have keep := (optionSome encBool).comp (snd encResidual encBool)
  have machine := optionElimWithInput (body := fun (_ : Residual) v => some v) solveResidual_poly fallback keep
  exact machine.of_enc_eq (fun q => by unfold solveWithLearning; cases solveResidual q <;> rfl)

def evaluateLearned (p : Query × Sample) : Option Bool := solveWithLearning (conditionInput p)

theorem evaluateLearned_exact {q : Query} {xs : Sample} {b : Bool} (found : evaluateLearned (q,xs) = some b) :
    b = project (original q) q.2 (assignment xs) :=
  Bool.eq_iff_iff.mpr ((solveWithLearning_exact found).trans (conditionInput_exact q xs))

theorem evaluateLearned_poly : ComputableInPolyTime evaluateLearned encPoint (encOption encBool) :=
  solveWithLearning_poly.comp conditionInput_poly

def evaluateCNFLearned (p : HornBlock.Query × Sample) : Option Bool := evaluateLearned (extract p.1,p.2)

theorem evaluateCNFLearned_exact {q : HornBlock.Query} {xs : Sample} {b : Bool}
    (found : evaluateCNFLearned (q,xs) = some b) : b = project q.1.eval q.2 (assignment xs) := by
  have same : original (extract q) = q.1.eval := funext (extract_exact q)
  simpa only [same,show (extract q).2 = q.2 from rfl] using evaluateLearned_exact found

theorem evaluateCNFLearned_poly : ComputableInPolyTime evaluateCNFLearned HornBlock.encPoint (encOption encBool) :=
  evaluateLearned_poly.comp ((extract_poly.comp (fst HornBlock.encQuery encNames)).prod (snd HornBlock.encQuery encNames))

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFLearned_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFLearned_poly
