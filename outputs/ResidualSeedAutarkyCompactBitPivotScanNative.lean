import ResidualSeedAutarkyCompactBitPivotScan
import ResidualSeedAutarkyCompactBitPivotQueryNative
import ResidualSeedAutarkyCompactSingleRailScanNative

namespace CanonicalResidual.SeedAutarky.Compact.BitPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConditionalHornPairs.Regional (partition_poly)
open Paired.RegionalProjection (buildBank_poly)

set_option maxRecDepth 17000
set_option maxHeartbeats 5800000
attribute [local irreducible] ComputableInPolyTime fromPrepared found quotientStep step
attribute [local irreducible] RailAlias.reduced RailAlias.collect SingleRail.step queryViews

private abbrev C := encCNF
private abbrev Ns := encList encNat
private abbrev P := encPair C RailAlias.encMoves

theorem fromPrepared_poly : ComputableInPolyTime (fun p : CNF Nat × RailAlias.Prepared => fromPrepared p.1 p.2)
    (encPair C P) Ns := by
  let recipe := snd C P
  have contracted := RailAlias.reduced_poly.comp recipe
  have banks := (map buildBank_poly).comp (queryViews_poly.comp (partition_poly.comp contracted))
  have source := (fst C P).prod recipe.snd'
  have wide : ComputableInPolyTime Paired.CoverSearch.widthThree C encBool := computableInPolyTime_all_length_le 3
  have within : ComputableInPolyTime admits P encBool := wide.comp (fst C RailAlias.encMoves)
  unfold fromPrepared
  exact (within.comp recipe).ite (RailAlias.collect_poly.comp (source.prod banks)) (const [])

theorem found_poly : ComputableInPolyTime found C Ns := by
  unfold found
  exact fromPrepared_poly.comp ((id' (encIn := C)).prod SingleRail.prepare_poly)

theorem quotientStep_poly : ComputableInPolyTime quotientStep C C := by
  unfold quotientStep
  exact UniformAutarky.erase_poly.comp (SeedAutarky.step_poly.prod found_poly)

theorem step_poly : ComputableInPolyTime step C C := by
  let root := encPair C Ns
  let source := fst C Ns
  let chosen := snd C Ns
  let early := UniformAutarky.erase_poly.comp ((SeedAutarky.step_poly.comp source).prod chosen)
  let extra := fst root C
  let residual := snd root C
  let test := (listIsEmpty' BatchBinary.encRow).comp residual
  let fallback := UniformAutarky.erase_poly.comp ((SingleRail.step_poly.comp extra.fst').prod extra.snd')
  unfold step
  exact ((test.ite residual fallback).comp ((id' (encIn := root)).prod early)).comp
    ((id' (encIn := C)).prod found_poly)

#print axioms fromPrepared_poly
#print axioms found_poly
#print axioms quotientStep_poly
#print axioms step_poly

end CanonicalResidual.SeedAutarky.Compact.BitPivot
