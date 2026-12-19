import ResidualSeedAutarkyCompactBoundaryTablesPreparedDenial
import ResidualSeedAutarkyCompactBoundaryTablesQuartetParityNative
import ResidualAffinePreparedDenialTerminalNative

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.PreparedDenial

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open AffineSharedElimination.Update (encBook encStage)

private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev S := encPair G C
private abbrev Out := encOption encBool

set_option maxRecDepth 19000
set_option maxHeartbeats 1800000
attribute [local irreducible] AffinePreparedDenialTerminal.solve ParityChain.decideLive

theorem attempt_poly : ComputableInPolyTime (fun p : CoverEliminate.AffineFrame.Tape × AffineAbsorption.State =>
    attempt p.1 p.2) (encPair encStage S) Out := by
  let b := (fst encStage S).fst'
  let f := (snd encStage S).snd'
  let fast := AffinePreparedDenialTerminal.solve_poly.comp (b.prod f)
  let slow := ParityChain.decideLive_poly.comp (snd encStage S)
  let x := optionElimWithInput (body := fun (_ : CoverEliminate.AffineFrame.Tape × AffineAbsorption.State) v => some v)
    fast slow ((optionSome encBool).comp (snd (encPair encStage S) encBool))
  refine x.of_enc_eq ?_
  intro p
  unfold attempt
  dsimp only [Function.comp_apply]
  cases AffinePreparedDenialTerminal.solve p.1.1 p.2.2 <;> rfl

theorem solve_poly : ComputableInPolyTime solve S Out := QuartetParity.solveUsing_poly (exit := attempt) attempt_poly

theorem sat_poly : ComputableInPolyTime sat C Out :=
  solve_poly.comp ((const (encOut := G) []).prod (id' (encIn := C)))

#print axioms attempt_poly
#print axioms solve_poly
#print axioms sat_poly

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.PreparedDenial
