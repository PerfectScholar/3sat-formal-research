import ResidualLinearPacketSyndromeWedgeComponentReadout
import ResidualLinearPacketSyndromeWedgeCoverFourNative
import ResidualAffinePhaseMaskJointFactorsNative
import ResidualLinearPacketCyclePairSimpleNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ComponentReadout

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineRows (encEqn)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.Simple (normalEdge_poly)

local notation "jointSolvePoly" => CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint.solve_poly

set_option maxHeartbeats 3100000
set_option maxRecDepth 14000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encPair N E
private abbrev Ws := encList W
private abbrev Names := encList N
private abbrev Q := encPair encBoard Ws
private abbrev G := XORSAT.encoding
private abbrev T := encPair G Q
private abbrev M := AffineClauseVolume.encQuery
private abbrev O := encOption B

private theorem sourceName_poly : ComputableInPolyTime sourceName N N := binary_mul' (const 2) id'

private theorem rawPort_poly : ComputableInPolyTime rawPort E N :=
  binary_add' (binary_mul' (const 2) NAE.pair_nat_poly) (const 1)

private theorem readoutName_poly : ComputableInPolyTime readoutName E N :=
  rawPort_poly.comp normalEdge_poly

private theorem xy_poly : ComputableInPolyTime xy W E :=
  (fst N E).prod (snd N E).fst'

private theorem xz_poly : ComputableInPolyTime xz W E :=
  (fst N E).prod (snd N E).snd'

theorem ports_poly : ComputableInPolyTime ports Ws Es := by
  let low := normalEdge_poly.comp xy_poly
  let high := normalEdge_poly.comp xz_poly
  exact (AutarkyProfile.dedup_poly E).comp (NAE.listFlatMap_poly (cons' low (cons' high (const []))))

private theorem renameEquation_poly : ComputableInPolyTime renameEquation encEqn encEqn := by
  have names : ComputableInPolyTime (fun e : AffineEquation Nat => e.vars) encEqn Names := by fun_prop
  have rhs : ComputableInPolyTime (fun e : AffineEquation Nat => e.rhs) encEqn B := by fun_prop
  exact encAffineEquation_mk_polyTime N ((map sourceName_poly).comp names) rhs

private theorem link_poly : ComputableInPolyTime link E encEqn := by
  let left := sourceName_poly.comp (fst N N)
  let right := sourceName_poly.comp (snd N N)
  exact encAffineEquation_mk_polyTime N (cons' rawPort_poly (cons' left (cons' right (const [])))) (const false)

private theorem readoutClause_poly : ComputableInPolyTime readoutClause W (encClause N) := by
  let first := (readoutName_poly.comp xy_poly).prod (const (encOut := B) true)
  let second := (readoutName_poly.comp xz_poly).prod (const (encOut := B) true)
  exact cons' first (cons' second (const []))

theorem mixed_poly : ComputableInPolyTime mixed T M := by
  let ws := (snd G Q).snd'
  let original := (map renameEquation_poly).comp active_poly
  let extra := (map link_poly).comp (ports_poly.comp ws)
  let clauses := (AutarkyProfile.dedup_poly (encClause N)).comp ((map readoutClause_poly).comp ws)
  exact (listAppend' original extra).prod clauses

theorem readoutJudge_poly : ComputableInPolyTime readoutJudge T O := (jointSolvePoly).comp mixed_poly

attribute [local irreducible] CoverFour.judge readoutJudge in
theorem judge_poly : ComputableInPolyTime judge T O := by
  apply (optionElimWithInput (body := fun (_ : State) b => some b) CoverFour.judge_poly
    readoutJudge_poly ((optionSome B).comp (snd T B))).of_enc_eq
  intro s
  cases h : CoverFour.judge s <;> simp [judge,h]

theorem solve_poly : ComputableInPolyTime solve T O := judge_poly.comp CoverFour.fastClose_poly

attribute [local irreducible] solve toPositiveOneInExactThreeSATThree in
theorem solveCNF_poly : ComputableInPolyTime solveCNF encCNF O :=
  solve_poly.comp (fromPositive_poly.comp computableInPolyTime_toPositiveOneInExactThreeSATThree)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ComponentReadout
