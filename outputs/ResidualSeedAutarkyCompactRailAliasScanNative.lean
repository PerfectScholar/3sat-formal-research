import ResidualSeedAutarkyCompactRailAliasScan
import ResidualSeedAutarkyCompactRailAliasNative
import ResidualSeedAutarkyCompactRegionalReleaseNative

namespace CanonicalResidual.SeedAutarky.Compact.RailAlias

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ConditionalHornPairs.Regional (partition partition_poly)
open CanonicalResidual.PinSummary.ExteriorScope
open Paired.RegionalProjection (Bank buildBank buildBank_poly live live_poly)
open Paired.RegionalProjection.Release (views views_poly)

set_option maxRecDepth 16500
set_option maxHeartbeats 3850000
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] prepare admits collect fromPrepared found quotientStep step
attribute [local irreducible] frame partition views buildBank live rename reduced

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev P := encPair C encMoves
private abbrev O := GuardImplicationTable.encOracle
private abbrev J := encPair Ns (encList O)
private abbrev Tb := encPair O (encList J)
private abbrev Tbs := encList Tb

theorem prepare_poly : ComputableInPolyTime prepare C P := by
  have named := (CNF.computableInPolyTime_distinctVars N).prod frame_poly
  unfold prepare
  exact ((snd Ns C).prod moves_poly).comp named

private theorem admits_poly : ComputableInPolyTime admits P B := by
  have wide : ComputableInPolyTime Paired.CoverSearch.widthThree C B := computableInPolyTime_all_length_le 3
  unfold admits
  exact bool_and' (changed_poly.comp (snd C encMoves)) (wide.comp (fst C encMoves))

theorem collect_poly : ComputableInPolyTime (fun p : (CNF Nat × Moves) × List Bank =>
    collect p.1.1 p.1.2 p.2) (encPair P Tbs) Ns := by
  let root := encPair P Tbs
  let query := encPair root N
  let ctx := fst query Tb
  let bank := snd query Tb
  let v := ctx.snd'
  let moves := ctx.fst'.fst'.snd'
  let sign (b : Bool) := const (encIn := encPair query Tb) (encOut := B) b
  let rail (b : Bool) := AutarkyWidth.rail_poly.comp (v.prod (sign b))
  have hit (b : Bool) := live_poly.comp (bank.prod (rename_poly.comp (moves.prod (rail b))))
  have any := anyWithInput
    (test := fun (p : ((CNF Nat × Moves) × List Bank) × Nat) bank =>
      live bank (rename p.1.1.2 (AutarkyWidth.rail (p.2,true))) ||
        live bank (rename p.1.1.2 (AutarkyWidth.rail (p.2,false))))
    (fst root N).snd' (bool_or' (hit true) (hit false))
  unfold collect
  exact filterWithInput (test := fun (p : (CNF Nat × Moves) × List Bank) n => p.2.any fun bank =>
      live bank (rename p.1.2 (AutarkyWidth.rail (n,true))) ||
        live bank (rename p.1.2 (AutarkyWidth.rail (n,false))))
    ((CNF.computableInPolyTime_distinctVars N).comp (fst P Tbs).fst') any

theorem fromPrepared_poly : ComputableInPolyTime (fun p : CNF Nat × Prepared => fromPrepared p.1 p.2)
    (encPair C P) Ns := by
  let recipe := snd C P
  have contracted := reduced_poly.comp recipe
  have banks := (map buildBank_poly).comp (views_poly.comp (partition_poly.comp contracted))
  have source := (fst C P).prod recipe.snd'
  unfold fromPrepared
  exact (admits_poly.comp recipe).ite (collect_poly.comp (source.prod banks)) (const [])

theorem found_poly : ComputableInPolyTime found C Ns := by
  unfold found
  exact fromPrepared_poly.comp ((id' (encIn := C)).prod prepare_poly)

theorem quotientStep_poly : ComputableInPolyTime quotientStep C C := by
  unfold quotientStep
  exact UniformAutarky.erase_poly.comp (SeedAutarky.step_poly.prod found_poly)

theorem step_poly : ComputableInPolyTime step C C := by
  have old : ComputableInPolyTime Paired.RegionalProjection.Release.combined C Ns :=
    listAppend' (Paired.foundWith_poly (Paired.CoverSearch.plan_poly 2))
      Paired.RegionalProjection.Release.found_poly
  let residual := snd C C
  let ask := (listIsEmpty' R).comp residual
  let fallback := UniformAutarky.erase_poly.comp
    (residual.prod (old.comp (fst C C)))
  unfold step
  exact (ask.ite residual fallback).comp ((id' (encIn := C)).prod quotientStep_poly)

#print axioms prepare_poly
#print axioms fromPrepared_poly
#print axioms found_poly
#print axioms step_poly

end CanonicalResidual.SeedAutarky.Compact.RailAlias
