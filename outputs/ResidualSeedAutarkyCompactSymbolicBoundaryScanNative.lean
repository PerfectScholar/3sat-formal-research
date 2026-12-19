import ResidualSeedAutarkyCompactSymbolicBoundaryScan
import ResidualSeedAutarkyCompactSymbolicBoundaryNative
import ResidualSeedAutarkyCompactBoundaryPairScanNative

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Symbolic

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 24500
set_option maxHeartbeats 1700000
attribute [local irreducible] ComputableInPolyTime route reachable collect found quotientStep step
attribute [local irreducible] RailAlias.reduced RailAlias.rename SingleRail.prepare PairCut.step
attribute [local irreducible] attempt reach FrozenRails.frozen FrozenRails.payloadWith

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev M := RailAlias.encMoves
private abbrev P := encPair C M
private abbrev D := encPair Ns encRoute

private theorem pack_poly :
    ComputableInPolyTime
      (fun p : CNF Nat × List Nat =>
        (attempt (FrozenRails.payloadWith p.1 p.2)).map fun r => (p.2,r))
      (encPair C Ns) (encOption D) := by
  let recipe := encPair C Ns
  have trial := attempt_poly.comp FrozenRails.payloadWith_poly
  have mask := (fst recipe encRoute).snd'
  exact optionMapWithInput (f := fun (p : CNF Nat × List Nat) r => (p.2,r))
    trial (mask.prod (snd recipe encRoute))

theorem route_poly : ComputableInPolyTime route P (encOption D) := by
  have wide : ComputableInPolyTime Paired.CoverSearch.widthThree C B := computableInPolyTime_all_length_le 3
  have test := wide.comp (fst C M)
  have packaged := pack_poly.comp (((id' (encIn := C)).prod FrozenRails.frozen_poly).comp RailAlias.reduced_poly)
  unfold route FactoredViews.quotient
  exact test.ite packaged (const none)

private theorem reachable_poly : ComputableInPolyTime (fun p : Plan × Nat => reachable p.1 p.2)
    (encPair D N) B := by
  let record := fst D N
  let coordinate := snd D N
  let used := contains record.fst' coordinate
  unfold reachable
  exact used.ite (const false) (reach_poly.comp (record.snd'.prod coordinate))

private theorem collect_poly : ComputableInPolyTime
    (fun p : (CNF Nat × RailAlias.Moves) × Plan => collect p.1.1 p.1.2 p.2) (encPair P D) Ns := by
  let root := encPair P D
  let data := fst root N
  let name := snd root N
  let rail (s : Bool) := AutarkyWidth.rail_poly.comp (name.prod (const (encOut := B) s))
  let image (s : Bool) := RailAlias.rename_poly.comp (data.fst'.snd'.prod (rail s))
  let bit (s : Bool) := reachable_poly.comp (data.snd'.prod (image s))
  have names := (CNF.computableInPolyTime_distinctVars N).comp (fst P D).fst'
  unfold collect
  exact filterWithInput (test := fun (p : (CNF Nat × RailAlias.Moves) × Plan) v =>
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
  let fallback := UniformAutarky.erase_poly.comp ((PairCut.step_poly.comp extra.fst').prod extra.snd')
  unfold step
  exact ((test.ite residual fallback).comp ((id' (encIn := root)).prod early)).comp
    ((id' (encIn := C)).prod found_poly)

#print axioms route_poly
#print axioms found_poly
#print axioms quotientStep_poly
#print axioms step_poly

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Symbolic
