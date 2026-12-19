import ResidualSeedAutarkyCompactSingleRailScan
import ResidualSeedAutarkyCompactSingleRailNative
import ResidualSeedAutarkyCompactRailAliasScanNative

namespace CanonicalResidual.SeedAutarky.Compact.SingleRail

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 17000
set_option maxHeartbeats 5200000
attribute [local irreducible] ComputableInPolyTime prepare found quotientStep step
attribute [local irreducible] frame moves RailAlias.fromPrepared RailAlias.step

private abbrev C := encCNF
private abbrev Ns := encList encNat
private abbrev P := encPair C RailAlias.encMoves

theorem prepare_poly : ComputableInPolyTime prepare C P := by
  unfold prepare
  exact ((id' (encIn := C)).prod moves_poly).comp frame_poly

theorem found_poly : ComputableInPolyTime found C Ns := by
  unfold found
  exact RailAlias.fromPrepared_poly.comp ((id' (encIn := C)).prod prepare_poly)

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
  let fallback := UniformAutarky.erase_poly.comp ((RailAlias.step_poly.comp extra.fst').prod extra.snd')
  unfold step
  exact ((test.ite residual fallback).comp ((id' (encIn := root)).prod early)).comp
    ((id' (encIn := C)).prod found_poly)

#print axioms prepare_poly
#print axioms found_poly
#print axioms quotientStep_poly
#print axioms step_poly

end CanonicalResidual.SeedAutarky.Compact.SingleRail
