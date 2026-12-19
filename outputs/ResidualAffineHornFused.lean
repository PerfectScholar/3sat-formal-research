import ResidualAffineDenialFusionNative
import ResidualAffineHornCovered

namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem encNames)
open TernaryTable (Sample assignment)

def fusedResidual (q : Residual) : Residual := (q.1,AffineDenialFusion.normalize q)

theorem fusedResidual_exact (q : Residual) : residualSAT (fusedResidual q) ↔ residualSAT q := by
  apply exists_congr
  intro a
  constructor <;> rintro ⟨holds,satisfied⟩
  · exact ⟨holds,(AffineDenialFusion.normalize_exact q holds).symm.trans satisfied⟩
  · exact ⟨holds,(AffineDenialFusion.normalize_exact q holds).trans satisfied⟩

theorem fusedResidual_poly : ComputableInPolyTime fusedResidual encResidual encResidual :=
  (fst encSystem encCNF).prod AffineDenialFusion.normalize_poly

def recoverWithFusion (q : Residual) : Option Bool :=
  match AffineClauseVolume.solve (fusedResidual q) with
  | some b => some b
  | none => solveWithLearning q

def solveWithFusion (q : Residual) : Option Bool :=
  match AffineClauseVolume.solve q with
  | some b => some b
  | none => recoverWithFusion q

theorem solveWithFusion_exact {q : Residual} {b : Bool} (found : solveWithFusion q = some b) :
    b = true ↔ residualSAT q := by
  cases first : AffineClauseVolume.solve q with
  | some v =>
    have same : v = b := by simpa only [solveWithFusion,first,Option.some.injEq] using found
    exact same ▸ AffineClauseVolume.solve_exact first
  | none =>
    cases second : AffineClauseVolume.solve (fusedResidual q) with
    | none => exact solveWithLearning_exact (by simpa only [solveWithFusion,first,recoverWithFusion,second] using found)
    | some v =>
      have same : v = b := by simpa only [solveWithFusion,first,recoverWithFusion,second,Option.some.injEq] using found
      exact same ▸ (AffineClauseVolume.solve_exact second).trans (fusedResidual_exact q)

theorem solveWithFusion_retains {q : Residual} {b : Bool} (found : solveWithCoverage q = some b) :
    solveWithFusion q = some b := by
  cases first : AffineClauseVolume.solve q with
  | some v => simpa only [solveWithCoverage,solveWithFusion,first] using found
  | none =>
    cases second : AffineClauseVolume.solve (fusedResidual q) with
    | none => simpa only [solveWithCoverage,solveWithFusion,recoverWithFusion,first,second] using found
    | some v =>
      have old := solveWithCoverage_exact found
      have new := (AffineClauseVolume.solve_exact second).trans (fusedResidual_exact q)
      have eq : v = b := Bool.eq_iff_iff.mpr (new.trans old.symm)
      simp only [solveWithFusion,first,recoverWithFusion,second,eq]

attribute [local irreducible] AffineClauseVolume.solve

private theorem recoverWithFusion_poly : ComputableInPolyTime recoverWithFusion encResidual (encOption encBool) := by
  have keep := (optionSome encBool).comp (snd encResidual encBool)
  have machine := optionElimWithInput (body := fun (_ : Residual) v => some v)
    (AffineClauseVolume.solve_poly.comp fusedResidual_poly) solveWithLearning_poly keep
  exact machine.of_enc_eq (fun q => by
    simp only [recoverWithFusion,Function.comp_apply]
    cases AffineClauseVolume.solve (fusedResidual q) <;> rfl)

theorem solveWithFusion_poly : ComputableInPolyTime solveWithFusion encResidual (encOption encBool) := by
  have keep := (optionSome encBool).comp (snd encResidual encBool)
  have machine := optionElimWithInput (body := fun (_ : Residual) v => some v)
    AffineClauseVolume.solve_poly recoverWithFusion_poly keep
  exact machine.of_enc_eq (fun q => by unfold solveWithFusion; cases AffineClauseVolume.solve q <;> rfl)

def evaluateFused (p : Query × Sample) : Option Bool := solveWithFusion (conditionInput p)

theorem evaluateFused_exact {q : Query} {xs : Sample} {b : Bool} (found : evaluateFused (q,xs) = some b) :
    b = project (original q) q.2 (assignment xs) :=
  Bool.eq_iff_iff.mpr ((solveWithFusion_exact found).trans (conditionInput_exact q xs))

theorem evaluateFused_poly : ComputableInPolyTime evaluateFused encPoint (encOption encBool) :=
  solveWithFusion_poly.comp conditionInput_poly

def evaluateCNFFused (p : HornBlock.Query × Sample) : Option Bool := evaluateFused (extract p.1,p.2)

theorem evaluateCNFFused_exact {q : HornBlock.Query} {xs : Sample} {b : Bool}
    (found : evaluateCNFFused (q,xs) = some b) : b = project q.1.eval q.2 (assignment xs) := by
  have same : original (extract q) = q.1.eval := funext (extract_exact q)
  simpa only [same,show (extract q).2 = q.2 from rfl] using evaluateFused_exact found

theorem evaluateCNFFused_poly : ComputableInPolyTime evaluateCNFFused HornBlock.encPoint (encOption encBool) :=
  evaluateFused_poly.comp ((extract_poly.comp (fst HornBlock.encQuery encNames)).prod (snd HornBlock.encQuery encNames))

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFFused_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFFused_poly
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.solveWithFusion_retains
