import ResidualSeedAutarkyCompactFactoredViewsScan
import ResidualSeedAutarkyCompactFactoredViewsNative
import ResidualSeedAutarkyCompactBitPivotScanNative

namespace CanonicalResidual.SeedAutarky.Compact.FactoredViews

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 20000
set_option maxHeartbeats 6750000
attribute [local irreducible] ComputableInPolyTime fromPrepared found quotientStep step
attribute [local irreducible] RailAlias.reduced RailAlias.rename BitPivot.step SingleRail.prepare build active

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev M := RailAlias.encMoves
private abbrev P := encPair C M
private abbrev K := encPair P encIndex

private theorem collect_poly : ComputableInPolyTime
    (fun p : (CNF Nat × RailAlias.Moves) × Index => collect p.1.1 p.1.2 p.2) K Ns := by
  let data := fst K N
  let name := snd K N
  let rail (s : Bool) := AutarkyWidth.rail_poly.comp (name.prod (const (encOut := B) s))
  let image (s : Bool) := RailAlias.rename_poly.comp (data.fst'.snd'.prod (rail s))
  let bit (s : Bool) := active_poly.comp (data.snd'.prod (image s))
  have names := (CNF.computableInPolyTime_distinctVars N).comp (fst P encIndex).fst'
  unfold collect
  exact filterWithInput (test := fun (p : (CNF Nat × RailAlias.Moves) × Index) v =>
    active p.2 (RailAlias.rename p.1.2 (AutarkyWidth.rail (v,true))) ||
    active p.2 (RailAlias.rename p.1.2 (AutarkyWidth.rail (v,false)))) names (bool_or' (bit true) (bit false))

theorem fromPrepared_poly : ComputableInPolyTime (fun p : CNF Nat × RailAlias.Prepared => fromPrepared p.1 p.2)
    (encPair C P) Ns := by
  let recipe := snd C P
  have indexed := build_poly.comp (RailAlias.reduced_poly.comp recipe)
  have source := (fst C P).prod recipe.snd'
  have wide : ComputableInPolyTime Paired.CoverSearch.widthThree C B := computableInPolyTime_all_length_le 3
  have test := wide.comp recipe.fst'
  unfold fromPrepared
  exact test.ite (collect_poly.comp (source.prod indexed)) (const [])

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
  let fallback := UniformAutarky.erase_poly.comp ((BitPivot.step_poly.comp extra.fst').prod extra.snd')
  unfold step
  exact ((test.ite residual fallback).comp ((id' (encIn := root)).prod early)).comp
    ((id' (encIn := C)).prod found_poly)

#print axioms fromPrepared_poly
#print axioms found_poly
#print axioms quotientStep_poly
#print axioms step_poly

end CanonicalResidual.SeedAutarky.Compact.FactoredViews
