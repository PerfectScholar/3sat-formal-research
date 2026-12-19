import ResidualAffineUnitPropagationNative
import ResidualAffineHornCollective

namespace CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encNames)
open TernaryTable (Sample assignment)

def decidePropagated (q : Residual) : Option Bool := AffineClauseVolume.solve (AffineUnitPropagation.normalize q)

theorem decidePropagated_exact {q : Residual} {b : Bool} (found : decidePropagated q = some b) :
    b = true ↔ residualSAT q :=
  (AffineClauseVolume.solve_exact found).trans (AffineUnitPropagation.normalize_sat q)

theorem decidePropagated_poly : ComputableInPolyTime decidePropagated encResidual (encOption encBool) :=
  AffineClauseVolume.solve_poly.comp AffineUnitPropagation.normalize_poly

private def recoverPropagated (q : Residual) : Option Bool :=
  match AffineUnitPropagation.solve q with
  | some b => some b
  | none => solveWithCollective q

def solveWithPropagation (q : Residual) : Option Bool :=
  match decidePropagated q with
  | some b => some b
  | none => recoverPropagated q

theorem solveWithPropagation_exact {q : Residual} {b : Bool} (found : solveWithPropagation q = some b) :
    b = true ↔ residualSAT q := by
  cases first : decidePropagated q with
  | some v =>
    have eq : v = b := by simpa only [solveWithPropagation,first,Option.some.injEq] using found
    exact eq ▸ decidePropagated_exact first
  | none =>
    cases second : AffineUnitPropagation.solve q with
    | none => exact solveWithCollective_exact (by
        simpa only [solveWithPropagation,first,recoverPropagated,second] using found)
    | some v =>
      have eq : v = b := by simpa only [solveWithPropagation,first,recoverPropagated,second,Option.some.injEq] using found
      exact eq ▸ AffineUnitPropagation.solve_exact second

theorem solveWithPropagation_retains {q : Residual} {b : Bool} (found : solveWithCollective q = some b) :
    solveWithPropagation q = some b := by
  have old := solveWithCollective_exact found
  cases first : decidePropagated q with
  | some v =>
    have same : v = b := Bool.eq_iff_iff.mpr ((decidePropagated_exact first).trans old.symm)
    simp [solveWithPropagation,first,same]
  | none =>
    cases second : AffineUnitPropagation.solve q with
    | none => simpa [solveWithPropagation,first,recoverPropagated,second] using found
    | some v =>
      have same : v = b := Bool.eq_iff_iff.mpr ((AffineUnitPropagation.solve_exact second).trans old.symm)
      simp [solveWithPropagation,first,recoverPropagated,second,same]

attribute [local irreducible] AffineUnitPropagation.solve decidePropagated

private theorem recoverPropagated_poly : ComputableInPolyTime recoverPropagated encResidual (encOption encBool) := by
  have keep := (optionSome encBool).comp (snd encResidual encBool)
  have machine := optionElimWithInput (body := fun (_ : Residual) v => some v)
    AffineUnitPropagation.solve_poly solveWithCollective_poly keep
  exact machine.of_enc_eq (fun q => by unfold recoverPropagated; cases AffineUnitPropagation.solve q <;> rfl)

theorem solveWithPropagation_poly : ComputableInPolyTime solveWithPropagation encResidual (encOption encBool) := by
  have keep := (optionSome encBool).comp (snd encResidual encBool)
  have machine := optionElimWithInput (body := fun (_ : Residual) v => some v)
    decidePropagated_poly recoverPropagated_poly keep
  exact machine.of_enc_eq (fun q => by unfold solveWithPropagation; cases decidePropagated q <;> rfl)

def evaluatePropagated (p : Query × Sample) : Option Bool := solveWithPropagation (conditionInput p)

theorem evaluatePropagated_exact {q : Query} {xs : Sample} {b : Bool} (found : evaluatePropagated (q,xs) = some b) :
    b = project (original q) q.2 (assignment xs) :=
  Bool.eq_iff_iff.mpr ((solveWithPropagation_exact found).trans (conditionInput_exact q xs))

theorem evaluatePropagated_poly : ComputableInPolyTime evaluatePropagated encPoint (encOption encBool) :=
  solveWithPropagation_poly.comp conditionInput_poly

def evaluateCNFPropagated (p : HornBlock.Query × Sample) : Option Bool := evaluatePropagated (extract p.1,p.2)

theorem evaluateCNFPropagated_exact {q : HornBlock.Query} {xs : Sample} {b : Bool}
    (found : evaluateCNFPropagated (q,xs) = some b) : b = project q.1.eval q.2 (assignment xs) := by
  have same : original (extract q) = q.1.eval := funext (extract_exact q)
  simpa only [same,show (extract q).2 = q.2 from rfl] using evaluatePropagated_exact found

theorem evaluateCNFPropagated_poly : ComputableInPolyTime evaluateCNFPropagated HornBlock.encPoint (encOption encBool) :=
  evaluatePropagated_poly.comp ((extract_poly.comp (fst HornBlock.encQuery encNames)).prod (snd HornBlock.encQuery encNames))

end CanonicalResidual.PhaseJoin.Cofactor.AffineHorn

#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.solveWithPropagation_retains
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFPropagated_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.AffineHorn.evaluateCNFPropagated_poly
