import ResidualSeedAutarkyCompactRegionalBank
import ResidualSeedAutarkyCompactPairedScanNative
import ResidualConditionalHornRegionalNative

namespace CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ConditionalHornPairs.Regional
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions regions_poly boundary boundary_poly)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxRecDepth 14000
set_option maxHeartbeats 4500000
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] localPackage reports prepare phasePanel buildBank live scan step

private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev P := encPair C C
private abbrev Z := encPair Ns encRegionalPlan
private abbrev Zs := encList Z
private abbrev Result := encPair C Zs
private abbrev Q := GuardImplicationTable.encOracle
private abbrev Qs := encList Q
private abbrev J := encPair Ns Qs
private abbrev Js := encList J
private abbrev Tb := encPair Q Js
private abbrev U := encOption Z
private abbrev Us := encList U

private theorem localPackage_poly : ComputableInPolyTime (fun q : Parts × Names => localPackage q.1 q.2)
    (encPair P Ns) U := by
  let arg := encPair P Ns
  let input := fst P Ns
  let names := (CNF.computableInPolyTime_distinctVars N).comp input.fst'
  let block := snd P Ns
  let ports := boundary_poly.comp (names.prod block)
  let slice := TwoTerminal.localRows_poly.comp (input.snd'.prod block)
  let choose := package_poly.comp (slice.prod ports)
  unfold localPackage
  exact optionMapWithInput (f := fun (q : Parts × Names) p => (q.2,p)) choose
    ((fst arg encRegionalPlan).snd'.prod (snd arg encRegionalPlan))

private theorem reports_poly : ComputableInPolyTime reports P Us := by
  unfold reports
  exact mapWithInput (f := localPackage) (regions_poly.comp (snd C C)) localPackage_poly

theorem prepare_poly : ComputableInPolyTime prepare P (encOption Result) := by
  let gather := CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples.filterMapWith
    (model := fun (_ : Parts) (z : Option Zone) => z) reports_poly (snd P U)
  let ready := allWithInput (test := fun (_ : Parts) (z : Option Zone) => z.isSome)
    reports_poly ((snd P U).optionIsSome)
  let hull := map ((snd Ns encRegionalPlan).fst')
  let core := listAppend' (fst C C) ((flatten BatchBinary.encRow).comp (hull.comp gather))
  unfold prepare
  exact ready.ite ((optionSome Result).comp (core.prod gather)) (const none)

private theorem phasePanel_poly :
    ComputableInPolyTime (fun p : CNF Nat × Zone => phasePanel p.1 p.2) (encPair C Z) J := by
  let input := encPair C Z
  let block := snd C Z
  let expanded := listAppend' (fst input C).fst' (snd input C)
  let tables := mapWithInput (f := fun (p : CNF Nat × Zone) s => GuardImplicationTable.build (p.1 ++ s))
    block.snd'.snd' (GuardImplicationTable.build_poly.comp expanded)
  unfold phasePanel
  exact block.fst'.prod tables

theorem buildBank_poly : ComputableInPolyTime buildBank Result Tb := by
  unfold buildBank
  exact (GuardImplicationTable.build_poly.comp (fst C Zs)).prod
    (mapWithInput (f := fun (p : Prepared) z => phasePanel p.1 z) (snd C Zs)
      (phasePanel_poly.comp ((fst Result Z).fst'.prod (snd Result Z))))

private theorem literal_poly : ComputableInPolyTime (fun p : Oracle × Nat => ClauseMinimum.live p.1 (p.2,true))
    (encPair Q N) B :=
  ClauseMinimum.live_poly.comp ((fst Q N).prod ((snd Q N).prod (const (encOut := B) true)))

private theorem anyLive_poly : ComputableInPolyTime (fun p : List Oracle × Nat =>
    p.1.any (fun o => ClauseMinimum.live o (p.2,true))) (encPair Qs N) B := by
  let input := encPair Qs N
  exact anyWithInput (test := fun (p : List Oracle × Nat) o => ClauseMinimum.live o (p.2,true))
    (fst Qs N) (literal_poly.comp ((snd input Q).prod (fst input Q).snd'))

theorem live_poly : ComputableInPolyTime (fun p : Bank × Nat => live p.1 p.2) (encPair Tb N) B := by
  let input := encPair Tb N
  let t := fst Tb N
  let query := snd Tb N
  have lookup : ComputableInPolyTime (fun p : Bank × Nat => owner p.1.2 p.2) input (encOption J) := by
    unfold owner
    exact findWithInput (test := fun (p : Bank × Nat) v => v.1.contains p.2) t.snd'
      (contains (snd input J).fst' (fst input J).snd')
  let baseAnswer := literal_poly.comp (t.fst'.prod query)
  let localAnswer := anyLive_poly.comp ((snd input J).snd'.prod (fst input J).snd')
  unfold live
  exact optionElimWithInput (body := fun (p : Bank × Nat) j =>
    j.2.any (fun o => ClauseMinimum.live o (p.2,true))) lookup baseAnswer localAnswer

theorem collectBank_poly : ComputableInPolyTime (fun p : CNF Nat × Prepared =>
    let bank := buildBank p.2
    p.1.distinctVars.filter (fun v => live bank (AutarkyWidth.rail (v,true)) ||
      live bank (AutarkyWidth.rail (v,false)))) (encPair C Result) Ns := by
  let context := encPair C Tb
  let input := encPair context N
  let m := (fst context N).snd'
  let v := snd context N
  let name (b : Bool) := AutarkyWidth.rail_poly.comp (v.prod (const (encOut := B) b))
  have check (b : Bool) := live_poly.comp (m.prod (name b))
  have keep := filterWithInput
    (test := fun (p : CNF Nat × Bank) v => live p.2 (AutarkyWidth.rail (v,true)) ||
      live p.2 (AutarkyWidth.rail (v,false)))
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C Tb)) (bool_or' (check true) (check false))
  exact keep.comp ((fst C Result).prod (buildBank_poly.comp (snd C Result)))

theorem scan_poly : ComputableInPolyTime scan C (encOption Ns) := by
  have width : ComputableInPolyTime CoverSearch.widthThree C B := computableInPolyTime_all_length_le 3
  have attempt := prepare_poly.comp (partition_poly.comp frame_poly)
  have choose := optionMapWithInput (f := fun f q =>
    let bank := buildBank q
    f.distinctVars.filter (fun v => live bank (AutarkyWidth.rail (v,true)) ||
      live bank (AutarkyWidth.rail (v,false)))) attempt collectBank_poly
  unfold scan
  exact (width.comp frame_poly).ite choose (const none)

theorem step_poly : ComputableInPolyTime step C C := by
  have old := Paired.stepWith_poly (CoverSearch.plan_poly 2)
  have remove := UniformAutarky.erase_poly.comp
    ((SeedAutarky.step_poly.comp (fst C Ns)).prod (snd C Ns))
  unfold step
  exact optionElimWithInput (body := fun f names => UniformAutarky.erase names (SeedAutarky.step f))
    scan_poly old remove

#print axioms prepare_poly
#print axioms buildBank_poly
#print axioms live_poly
#print axioms scan_poly
#print axioms step_poly

end CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection
