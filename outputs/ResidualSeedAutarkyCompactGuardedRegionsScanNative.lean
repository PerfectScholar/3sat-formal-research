import ResidualSeedAutarkyCompactGuardedRegionsScan
import ResidualSeedAutarkyCompactGuardedRegionsNative
import ResidualSeedAutarkyCompactFactoredViewsScanNative

namespace CanonicalResidual.SeedAutarky.Compact.GuardedRegions

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open ConditionalHornPairs.Regional (partition_poly)
open Paired.RegionalProjection (Prepared buildBank_poly live live_poly)

set_option maxRecDepth 24500
set_option maxHeartbeats 8400000
attribute [local irreducible] ComputableInPolyTime route reachable collect found quotientStep step
attribute [local irreducible] RailAlias.reduced RailAlias.rename SingleRail.prepare FactoredViews.step

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev M := RailAlias.encMoves
private abbrev P := encPair C M
private abbrev Q := GuardImplicationTable.encOracle
private abbrev J := encPair Ns (encList Q)
private abbrev Tb := encPair Q (encList J)
private abbrev Tbs := encList Tb
private abbrev D := encPair Ns Tbs

private theorem pack_poly :
    ComputableInPolyTime
      (fun p : CNF Nat × List Nat => (attempt (ConditionalHornPairs.Regional.partition
        (FrozenRails.payloadWith p.1 p.2))).map fun qs => (p.2,qs.map Paired.RegionalProjection.buildBank))
      (encPair C Ns) (encOption D) := by
  let recipe := encPair C Ns
  have trial := attempt_poly.comp (partition_poly.comp FrozenRails.payloadWith_poly)
  have generated := (map buildBank_poly).comp (snd recipe encViews)
  have mask := (fst recipe encViews).snd'
  exact optionMapWithInput (f := fun (p : CNF Nat × List Nat) qs =>
    (p.2,qs.map Paired.RegionalProjection.buildBank)) trial (mask.prod generated)

theorem route_poly : ComputableInPolyTime route P (encOption D) := by
  have wide : ComputableInPolyTime Paired.CoverSearch.widthThree C B := computableInPolyTime_all_length_le 3
  have test := wide.comp (fst C M)
  have packaged := pack_poly.comp (((id' (encIn := C)).prod FrozenRails.frozen_poly).comp RailAlias.reduced_poly)
  unfold route FactoredViews.quotient
  exact test.ite packaged (const none)

private theorem reachable_poly : ComputableInPolyTime (fun p : Route × Nat => reachable p.1 p.2)
    (encPair D N) B := by
  let root := encPair D N
  let record := fst D N
  let coordinate := snd D N
  let one := snd root Tb
  let name := (fst root Tb).snd'
  let used := contains record.fst' coordinate
  have checks := anyWithInput (test := fun (p : Route × Nat) t => live t p.2)
    record.snd' (live_poly.comp (one.prod name))
  unfold reachable
  exact used.ite (const false) checks

private theorem collect_poly : ComputableInPolyTime
    (fun p : (CNF Nat × RailAlias.Moves) × Route => collect p.1.1 p.1.2 p.2) (encPair P D) Ns := by
  let root := encPair P D
  let data := fst root N
  let name := snd root N
  let rail (s : Bool) := AutarkyWidth.rail_poly.comp (name.prod (const (encOut := B) s))
  let image (s : Bool) := RailAlias.rename_poly.comp (data.fst'.snd'.prod (rail s))
  let bit (s : Bool) := reachable_poly.comp (data.snd'.prod (image s))
  have names := (CNF.computableInPolyTime_distinctVars N).comp (fst P D).fst'
  unfold collect
  exact filterWithInput (test := fun (p : (CNF Nat × RailAlias.Moves) × Route) v =>
    reachable p.2 (RailAlias.rename p.1.2 (AutarkyWidth.rail (v,true))) ||
    reachable p.2 (RailAlias.rename p.1.2 (AutarkyWidth.rail (v,false)))) names (bool_or' (bit true) (bit false))

theorem found_poly : ComputableInPolyTime found C Ns := by
  let source := encPair C P
  let cached := snd C P
  let solve := route_poly.comp cached
  let fields := ((fst source D).fst'.prod (fst source D).snd'.snd').prod (snd source D)
  have someRoute := collect_poly.comp fields
  have selected := optionElimWithInput (body := fun (p : CNF Nat × RailAlias.Prepared) index => collect p.1 p.2.2 index)
    solve (const []) someRoute
  refine (selected.comp ((id' (encIn := C)).prod SingleRail.prepare_poly)).of_enc_eq ?_
  intro f
  cases h : route (prepare f) <;> simp [found,h]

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
  let fallback := UniformAutarky.erase_poly.comp ((FactoredViews.step_poly.comp extra.fst').prod extra.snd')
  unfold step
  exact ((test.ite residual fallback).comp ((id' (encIn := root)).prod early)).comp
    ((id' (encIn := C)).prod found_poly)

#print axioms route_poly
#print axioms found_poly
#print axioms quotientStep_poly
#print axioms step_poly

end CanonicalResidual.SeedAutarky.Compact.GuardedRegions
