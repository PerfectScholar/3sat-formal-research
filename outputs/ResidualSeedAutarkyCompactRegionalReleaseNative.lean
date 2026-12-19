import ResidualSeedAutarkyCompactRegionalReleaseScan
import ResidualSeedAutarkyCompactRegionalLocksNative

namespace CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection.Release

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ConditionalHornPairs.Regional (Names Parts partition partition_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (boundary boundary_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions_poly -> sourceRegions_poly
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxRecDepth 16500
set_option maxHeartbeats 4100000
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] atRegion catalogue assemble outside withSlice views collect found combined step
attribute [local irreducible] frame partition buildBank live

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev Cs := encList C
private abbrev B := encBool
private abbrev P := encPair C C
private abbrev Z := encPair Ns encRegionalPlan
private abbrev Zs := encList Z
private abbrev E := encPair Z B
private abbrev Es := encList E
private abbrev U := encPair C Zs
private abbrev Us := encList U
private abbrev Q := GuardImplicationTable.encOracle
private abbrev J := encPair Ns (encList Q)
private abbrev Tb := encPair Q (encList J)
private abbrev Tbs := encList Tb

private theorem atRegion_poly : ComputableInPolyTime (fun p : Parts × Names => atRegion p.1 p.2)
    (encPair P Ns) E := by
  let part := fst P Ns
  let b := snd P Ns
  let names := (CNF.computableInPolyTime_distinctVars N).comp part.fst'
  let ports := boundary_poly.comp (names.prod b)
  let body := TwoTerminal.localRows_poly.comp (part.snd'.prod b)
  let cut := (CoverSearch.plan_poly 1).comp body
  let tag := encPair encRegionalPlan B
  let classified := Partial.classifyLocal_poly.comp ((b.prod ports).prod cut)
  have pack : ComputableInPolyTime (fun p : Names × (RegionalPlan × Bool) => ((p.1,p.2.1),p.2.2))
      (encPair Ns tag) E := ((fst Ns tag).prod (snd Ns tag).fst').prod (snd Ns tag).snd'
  unfold atRegion
  exact pack.comp (b.prod classified)

theorem catalogue_poly : ComputableInPolyTime catalogue P Es := by
  unfold catalogue
  exact mapWithInput (f := atRegion) (sourceRegions_poly.comp (snd C C)) atRegion_poly

theorem assemble_poly : ComputableInPolyTime (fun p : CNF Nat × List Zone => assemble p.1 p.2) U C := by
  let summaries := (map (snd Ns encRegionalPlan).fst').comp (snd C Zs)
  unfold assemble
  exact listAppend' (fst C Zs) ((flatten R).comp summaries)

private theorem outside_poly : ComputableInPolyTime (fun p : List Zone × Names => outside p.1 p.2)
    (encPair Zs Ns) Zs := by
  let i := encPair Zs Ns
  let hb := (fst i Z).snd'
  let name := (snd i Z).fst'
  unfold outside
  exact filterWithInput (test := fun (p : List Zone × Names) z => !(z.1 == p.2))
    (fst Zs Ns) (bool_not.comp (beq name hb))

theorem withSlice_poly : ComputableInPolyTime (fun p : (CNF Nat × List Zone) × Tagged =>
    withSlice p.1.1 p.1.2 p.2) (encPair U E) Us := by
  let i := encPair U E
  let base := (fst U E).fst'
  let all := (fst U E).snd'
  let tag := snd U E
  let other := outside_poly.comp (all.prod tag.fst'.fst')
  let core := assemble_poly.comp (base.prod other)
  let cases := tag.fst'.snd'.snd'
  let ctx := encPair i C
  have each : ComputableInPolyTime (fun p : ((CNF Nat × List Zone) × Tagged) × CNF Nat =>
      (assemble p.1.1.1 (outside p.1.1.2 p.1.2.1.1) ++ p.2,outside p.1.1.2 p.1.2.1.1)) ctx U :=
    (listAppend' (core.comp (fst i C)) (snd i C)).prod (other.comp (fst i C))
  have selected := mapWithInput (f := fun (p : (CNF Nat × List Zone) × Tagged) s =>
    (assemble p.1.1 (outside p.1.2 p.2.1.1) ++ s,outside p.1.2 p.2.1.1)) cases each
  unfold withSlice
  exact tag.snd'.ite selected (const [])

theorem views_poly : ComputableInPolyTime views P Us := by
  let input := encPair C Es
  let base := fst C Es
  let all := snd C Es
  let zones := (map (fst Z B)).comp all
  let ordinary := base.prod zones
  let phaseInput := encPair input E
  have output := withSlice_poly.comp ((ordinary.comp (fst input E)).prod (snd input E))
  have additional := flatMapWithInput
    (f := fun (p : CNF Nat × List Tagged) e => withSlice p.1 (p.2.map Prod.fst) e) all output
  have start := (assemble_poly.comp ordinary).prod zones
  unfold views
  exact (cons' start additional).comp ((fst C C).prod catalogue_poly)

private theorem collect_poly : ComputableInPolyTime (fun p : List Bank × CNF Nat =>
    collect p.1 p.2) (encPair Tbs C) Ns := by
  let root := encPair Tbs C
  let query := encPair root N
  let i := encPair query Tb
  let bank := snd query Tb
  let v := (fst query Tb).snd'
  let rail (b : Bool) := AutarkyWidth.rail_poly.comp (v.prod (const (encOut := B) b))
  have check (b : Bool) := live_poly.comp (bank.prod (rail b))
  have possible := anyWithInput
    (test := fun (p : (List Bank × CNF Nat) × Nat) bank =>
      live bank (AutarkyWidth.rail (p.2,true)) || live bank (AutarkyWidth.rail (p.2,false)))
    (fst root N).fst' (bool_or' (check true) (check false))
  unfold collect
  exact filterWithInput (test := fun (p : List Bank × CNF Nat) v => p.1.any fun b =>
      live b (AutarkyWidth.rail (v,true)) || live b (AutarkyWidth.rail (v,false)))
    ((CNF.computableInPolyTime_distinctVars N).comp (snd Tbs C)) possible

theorem found_poly : ComputableInPolyTime found C Ns := by
  have width : ComputableInPolyTime CoverSearch.widthThree C B := computableInPolyTime_all_length_le 3
  have candidates := views_poly.comp (partition_poly.comp frame_poly)
  have bank := (map buildBank_poly).comp candidates
  unfold found
  exact (width.comp frame_poly).ite (collect_poly.comp (bank.prod (id' (encIn := C)))) (const [])

theorem step_poly : ComputableInPolyTime step C C := by
  have old := Paired.foundWith_poly (CoverSearch.plan_poly 2)
  have names : ComputableInPolyTime combined C Ns := by
    unfold combined
    exact listAppend' old found_poly
  unfold step
  exact UniformAutarky.erase_poly.comp (SeedAutarky.step_poly.prod names)

#print axioms catalogue_poly
#print axioms views_poly
#print axioms found_poly
#print axioms step_poly

end CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection.Release
