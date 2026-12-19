import ResidualSeedAutarkyCompactComponentScan
import ResidualSeedAutarkyCompactNative
import ResidualAffineBoundarySyndromeNative

namespace CanonicalResidual.SeedAutarky.Compact.Components

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts parts_poly)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] frame ready buildPanel panels hosts owner testName collect found step

private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev O := GuardImplicationTable.encOracle
private abbrev J := encPair Ns O
private abbrev Js := encList J

private theorem ready_poly : ComputableInPolyTime ready C Cs := by
  unfold ready
  exact filterWithInput (test := fun (_ : CNF Nat) g => ClauseMinimum.narrow g)
    (parts_poly.comp frame_poly) (ClauseMinimum.narrow_poly.comp (snd C C))

private theorem buildPanel_poly : ComputableInPolyTime buildPanel C J := by
  unfold buildPanel
  exact (CNF.computableInPolyTime_distinctVars N).prod GuardImplicationTable.build_poly

theorem panels_poly : ComputableInPolyTime panels C Js := by
  unfold panels
  exact (map buildPanel_poly).comp ready_poly

theorem owner_poly {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List (List Nat × α) × Nat => owner p.1 p.2)
      (encPair (encList (encPair Ns enc)) N) (encOption (encPair Ns enc)) := by
  let panel := encPair Ns enc
  let bank := encList panel
  let input := encPair bank N
  let query := (fst input panel).snd'
  have name := AutarkyWidth.rail_poly.comp (query.prod (const (encOut := B) true))
  have check : ComputableInPolyTime (fun p : (List (List Nat × α) × Nat) × (List Nat × α) =>
      hosts p.1.2 p.2) (encPair input panel) B := by
    unfold hosts
    exact contains (snd input panel).fst' name
  unfold owner
  exact findWithInput (test := fun (p : List (List Nat × α) × Nat) j => hosts p.2 j) (fst bank N) check

private theorem testName_poly :
    ComputableInPolyTime (fun p : List Panel × Nat => testName p.1 p.2) (encPair Js N) B := by
  let input := encPair Js N
  have query : ComputableInPolyTime (fun p : (List Panel × Nat) × Panel => possible p.2.2 p.1.2)
      (encPair input J) B :=
    Compact.possible_poly.comp ((snd input J).snd'.prod (fst input J).snd')
  unfold testName
  exact optionElimWithInput (body := fun (p : List Panel × Nat) (j : Panel) => possible j.2 p.2)
    (owner_poly O) (const (encOut := B) false) query

private theorem collect_poly : ComputableInPolyTime (fun p : CNF Nat × List Panel => collect p.1 p.2)
    (encPair C Js) Ns := by
  let input := encPair C Js
  have names : ComputableInPolyTime (fun p : CNF Nat × List Panel => p.1.distinctVars) input Ns :=
    (CNF.computableInPolyTime_distinctVars N).comp (fst C Js)
  have use : ComputableInPolyTime (fun p : (CNF Nat × List Panel) × Nat => testName p.1.2 p.2)
      (encPair input N) B :=
    testName_poly.comp ((fst input N).snd'.prod (snd input N))
  unfold collect
  exact filterWithInput (test := fun (p : CNF Nat × List Panel) (v : Nat) => testName p.2 v) names use

theorem found_poly : ComputableInPolyTime found C Ns := by
  unfold found
  exact collect_poly.comp ((id' (encIn := C)).prod panels_poly)

theorem step_poly : ComputableInPolyTime step C C := by
  unfold step
  exact UniformAutarky.erase_poly.comp (SeedAutarky.step_poly.prod found_poly)

#print axioms panels_poly
#print axioms owner_poly
#print axioms found_poly
#print axioms step_poly

end CanonicalResidual.SeedAutarky.Compact.Components
