import ResidualSeedAutarkyCompactPairedScan
import ResidualSeedAutarkyCompactPairedNative
import ResidualSeedAutarkyCompactComponentNative
import ResidualBinaryBankTernaryTripleNative

namespace CanonicalResidual.SeedAutarky.Compact.Paired

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts_poly)

set_option maxRecDepth 8500
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] buildPanel atPartWith panelsWith reachable testName collect foundWith stepWith

private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev O := GuardImplicationTable.encOracle
private abbrev Os := encList O
private abbrev J := encPair Ns Os
private abbrev Js := encList J

private theorem buildPanel_poly : ComputableInPolyTime (fun p : CNF Nat × List (CNF Nat) =>
    buildPanel p.1 p.2) (encPair C Cs) J := by
  unfold buildPanel
  exact ((CNF.computableInPolyTime_distinctVars N).comp (fst C Cs)).prod
    ((map GuardImplicationTable.build_poly).comp (snd C Cs))

private theorem atPartWith_poly {pick : Planner} (pickTime : ComputableInPolyTime pick C (encOption Cs)) :
    ComputableInPolyTime (atPartWith pick) C (encOption J) := by
  unfold atPartWith
  exact optionMapWithInput (f := buildPanel) pickTime buildPanel_poly

theorem panelsWith_poly {pick : Planner} (pickTime : ComputableInPolyTime pick C (encOption Cs)) :
    ComputableInPolyTime (panelsWith pick) C Js := by
  have parts := parts_poly.comp frame_poly
  have index := (atPartWith_poly pickTime).comp (snd C C)
  unfold panelsWith
  exact CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples.filterMapWith
    (model := fun (_ : CNF Nat) g => atPartWith pick g) parts index

theorem panels_poly : ComputableInPolyTime panels C Js := panelsWith_poly plan_poly

private theorem reachable_poly :
    ComputableInPolyTime (fun p : List Oracle × Nat => reachable p.1 p.2) (encPair Os N) B := by
  let input := encPair Os N
  have query : ComputableInPolyTime (fun p : (List Oracle × Nat) × Oracle => possible p.2 p.1.2)
      (encPair input O) B :=
    Compact.possible_poly.comp ((snd input O).prod (fst input O).snd')
  unfold reachable
  exact anyWithInput (test := fun (p : List Oracle × Nat) o => possible o p.2) (fst Os N) query

private theorem testName_poly :
    ComputableInPolyTime (fun p : List Panel × Nat => testName p.1 p.2) (encPair Js N) B := by
  let input := encPair Js N
  have lookup : ComputableInPolyTime (fun p : List Panel × Nat => Components.owner p.1 p.2)
      input (encOption J) := Components.owner_poly Os
  have query : ComputableInPolyTime (fun p : (List Panel × Nat) × Panel => reachable p.2.2 p.1.2)
      (encPair input J) B :=
    reachable_poly.comp ((snd input J).snd'.prod (fst input J).snd')
  unfold testName
  exact optionElimWithInput (body := fun (p : List Panel × Nat) (j : Panel) => reachable j.2 p.2)
    lookup (const (encOut := B) false) query

private theorem collect_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Panel => collect p.1 p.2) (encPair C Js) Ns := by
  let input := encPair C Js
  have names : ComputableInPolyTime (fun p : CNF Nat × List Panel => p.1.distinctVars) input Ns :=
    (CNF.computableInPolyTime_distinctVars N).comp (fst C Js)
  have use : ComputableInPolyTime (fun p : (CNF Nat × List Panel) × Nat => testName p.1.2 p.2)
      (encPair input N) B :=
    testName_poly.comp ((fst input N).snd'.prod (snd input N))
  unfold collect
  exact filterWithInput (test := fun (p : CNF Nat × List Panel) (v : Nat) => testName p.2 v) names use

theorem foundWith_poly {pick : Planner} (pickTime : ComputableInPolyTime pick C (encOption Cs)) :
    ComputableInPolyTime (foundWith pick) C Ns := by
  unfold foundWith
  exact collect_poly.comp ((id' (encIn := C)).prod (panelsWith_poly pickTime))

theorem stepWith_poly {pick : Planner} (pickTime : ComputableInPolyTime pick C (encOption Cs)) :
    ComputableInPolyTime (stepWith pick) C C := by
  unfold stepWith
  exact UniformAutarky.erase_poly.comp (SeedAutarky.step_poly.prod (foundWith_poly pickTime))

theorem found_poly : ComputableInPolyTime found C Ns := foundWith_poly plan_poly

theorem step_poly : ComputableInPolyTime step C C := stepWith_poly plan_poly

#print axioms panels_poly
#print axioms found_poly
#print axioms step_poly

end CanonicalResidual.SeedAutarky.Compact.Paired
