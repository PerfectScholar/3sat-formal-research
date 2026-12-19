import ResidualSeedAutarkyCompactBitPivotRegions
import ResidualSeedAutarkyCompactBitPivotNative
import ResidualSeedAutarkyCompactRegionalReleaseNative

namespace CanonicalResidual.SeedAutarky.Compact.BitPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ConditionalHornPairs.Regional (Names Parts)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (boundary boundary_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions_poly -> sourceRegions_poly, regions -> sourceRegions
open Paired.RegionalProjection
open Paired.RegionalProjection.Release (Tagged assemble withSlice)

set_option maxRecDepth 16500
set_option maxHeartbeats 4100000
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] atRegion catalogue views Release.assemble Release.withSlice

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev C := encCNF
private abbrev B := encBool
private abbrev P := encPair C C
private abbrev Z := encPair Ns encRegionalPlan
private abbrev Zs := encList Z
private abbrev E := encPair Z B
private abbrev Es := encList E
private abbrev U := encPair C Zs
private abbrev Us := encList U

private theorem atRegion_poly : ComputableInPolyTime (fun p : Parts × Names => atRegion p.1 p.2)
    (encPair P Ns) E := by
  let part := fst P Ns
  let b := snd P Ns
  let names := (CNF.computableInPolyTime_distinctVars N).comp part.fst'
  let ports := boundary_poly.comp (names.prod b)
  let body := TwoTerminal.localRows_poly.comp (part.snd'.prod b)
  let cut := plan_poly.comp body
  let tag := encPair encRegionalPlan B
  let classified := Partial.classifyLocal_poly.comp ((b.prod ports).prod cut)
  have pack : ComputableInPolyTime (fun p : Names × (RegionalPlan × Bool) => ((p.1,p.2.1),p.2.2))
      (encPair Ns tag) E := ((fst Ns tag).prod (snd Ns tag).fst').prod (snd Ns tag).snd'
  unfold atRegion
  exact pack.comp (b.prod classified)

theorem catalogue_poly : ComputableInPolyTime catalogue P Es := by
  unfold catalogue
  exact mapWithInput (f := atRegion) (sourceRegions_poly.comp (snd C C)) atRegion_poly

theorem views_poly : ComputableInPolyTime views P Us := by
  let input := encPair C Es
  let base := fst C Es
  let all := snd C Es
  let zones := (map (fst Z B)).comp all
  let ordinary := base.prod zones
  let phaseInput := encPair input E
  have output := Release.withSlice_poly.comp ((ordinary.comp (fst input E)).prod (snd input E))
  have additional := flatMapWithInput
    (f := fun (p : CNF Nat × List Tagged) e => withSlice p.1 (p.2.map Prod.fst) e) all output
  have start := (Release.assemble_poly.comp ordinary).prod zones
  unfold views
  exact (cons' start additional).comp ((fst C C).prod catalogue_poly)

private theorem released_slices_le (p : Parts) (b : Names) (active : (atRegion p b).2 = true) :
    (atRegion p b).1.2.2.length ≤ 3 := by
  cases cut : localPlan p b with
  | none => simp [atRegion,Partial.classifyLocal,cut] at active
  | some bs =>
    cases hit : fromSlices bs (boundary p.1.distinctVars b)
    · simpa [atRegion,Partial.classifyLocal,cut,hit] using plan_size cut
    · simp [atRegion,Partial.classifyLocal,cut,hit] at active

theorem views_length (p : Parts) : (views p).length ≤ 1 + 3 * (sourceRegions p.2).length := by
  let all := catalogue p
  let zones := all.map Prod.fst
  have each : ∀ e ∈ all,(withSlice p.1 zones e).length ≤ 3 := by
    intro e he
    have listed : e ∈ (sourceRegions p.2).map (atRegion p) := by simpa only [all,catalogue] using he
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp listed
    by_cases flag : (atRegion p b).2 = true
    · simpa [withSlice,flag] using released_slices_le p b flag
    · simp [withSlice,flag]
  have total := List.sum_le_sum (f := fun e => (withSlice p.1 zones e).length) (g := fun _ => 3) each
  rw [List.map_const',List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_comm _ 3] at total
  have out : (all.flatMap (withSlice p.1 zones)).length ≤ 3 * (sourceRegions p.2).length := by
    simpa only [all,catalogue,List.length_map,List.length_flatMap] using total
  simpa only [views,all,zones,List.length_cons,Nat.add_comm _ 1] using Nat.add_le_add_left out 1

#print axioms views_length
#print axioms catalogue_poly
#print axioms views_poly

end CanonicalResidual.SeedAutarky.Compact.BitPivot
