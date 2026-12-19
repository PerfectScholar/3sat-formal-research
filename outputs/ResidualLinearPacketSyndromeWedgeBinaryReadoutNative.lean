import ResidualLinearPacketSyndromeWedgeBinaryReadout
import ResidualLinearPacketSyndromeWedgeComponentReadoutNative
import ResidualAffinePhaseMaskJointFactorsNative
import ResidualAffineBinaryAbsorptionNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.BinaryReadout

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open AffineRows (Equations encEqn)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

local notation "oldFactorSolvePoly" => CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.solve_poly

set_option maxHeartbeats 3100000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encEqn
private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev Q := AffineClauseVolume.encQuery
private abbrev W := encPair N (encPair N N)
private abbrev T := encPair G (encPair encBoard (encList W))

theorem widthCheck_poly : ComputableInPolyTime widthCheck G B := by
  have names : ComputableInPolyTime (fun e : AffineEquation Nat => e.vars) E (encList N) := by fun_prop
  have each := unary_le' ((length_list N).comp names) (const 2)
  exact allWithInput (test := fun (_ : Equations) e => decide (e.vars.length ≤ 2))
    (id' (encIn := G)) (each.comp (snd G E))

theorem clauseCheck_poly : ComputableInPolyTime clauseCheck C B := by
  let lit := encPair N B
  let row := encList lit
  let each := unary_le' (length_list lit) (const 2)
  exact allWithInput (test := fun (_ : CNF Nat) c => decide (c.length ≤ 2))
    (id' (encIn := C)) (each.comp (snd C row))

attribute [local irreducible] widthCheck clauseCheck in
theorem binaryJudge_poly : ComputableInPolyTime binaryJudge Q O := by
  let base := fst G C
  let residual := snd G C
  let fit := bool_and' (widthCheck_poly.comp base) (clauseCheck_poly.comp residual)
  let compiled := listAppend' residual (Cofactor.AffineHorn.asCNF_poly.comp base)
  exact fit.ite' ((optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp compiled)) (const none)

theorem prefer_poly {A : Type} {enc : A ↪ List Bool} {first second : A → Option Bool}
    (f : ComputableInPolyTime first enc O) (g : ComputableInPolyTime second enc O) :
    ComputableInPolyTime (fun a => (first a).orElse (fun _ => second a)) enc O := by
  apply (optionElimWithInput (body := fun (_ : A) b => some b) f g
    ((optionSome B).comp (snd enc B))).of_enc_eq
  intro a
  cases first a <;> rfl

theorem packetJudge_poly : ComputableInPolyTime packetJudge Q O :=
  prefer_poly binaryJudge_poly AffineClauseVolume.BoundedOverlap.solve_poly

theorem direct_poly : ComputableInPolyTime direct Q O :=
  CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect_poly.comp
    ((map packetJudge_poly).comp Joint.packets_poly)

theorem mixedJudge_poly : ComputableInPolyTime mixedJudge Q O :=
  prefer_poly direct_poly oldFactorSolvePoly

theorem judge_poly : ComputableInPolyTime judge T O :=
  prefer_poly CoverFour.judge_poly (mixedJudge_poly.comp ComponentReadout.mixed_poly)

theorem solve_poly : ComputableInPolyTime solve T O := judge_poly.comp CoverFour.fastClose_poly

attribute [local irreducible] solve toPositiveOneInExactThreeSATThree in
theorem solveCNF_poly : ComputableInPolyTime solveCNF encCNF O :=
  solve_poly.comp (fromPositive_poly.comp computableInPolyTime_toPositiveOneInExactThreeSATThree)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.BinaryReadout
