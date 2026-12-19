import ResidualSeedAutarkyCompactRegionalLocks
import ResidualSeedAutarkyCompactRegionalBankNative

namespace CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection.Partial

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ConditionalHornPairs.Regional (Names Parts partition partition_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (boundary boundary_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions_poly -> sourceRegions_poly
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxRecDepth 16500
set_option maxHeartbeats 4800000
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] atRegion prepare found combined step frame partition buildBank live

private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev R := BatchBinary.encRow
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev P := encPair C C
private abbrev Z := encPair Ns encRegionalPlan
private abbrev Result := encPair C (encList Z)
private abbrev Inputs := encPair Ns Ns
private abbrev MaybePhases := encOption Cs
private abbrev Choice := encPair Inputs MaybePhases
private abbrev ChoiceWith := encPair Choice Cs

theorem zeroUnits_poly : ComputableInPolyTime zeroUnits Ns C := by
  let l : ComputableInPolyTime (fun v : Nat => (v,false)) N BatchBinary.encLit :=
    (id' (encIn := N)).prod (const (encOut := B) false)
  unfold zeroUnits
  exact map (cons' l (const (encOut := R) []))

theorem classifyLocal_poly : ComputableInPolyTime
    (fun p : (Names × Names) × Option (List (CNF Nat)) => classifyLocal p.1.1 p.1.2 p.2)
    Choice (encPair encRegionalPlan B) := by
  let tagged := encPair encRegionalPlan B
  let outer := fst Inputs MaybePhases
  let ports := zeroUnits_poly.comp outer.snd'
  let whole := zeroUnits_poly.comp outer.fst'
  have defaultPlan := (ports.prod (cons' whole (const (encOut := Cs) []))).prod
    (const (encOut := B) false)
  let context := fst Choice Cs
  let phases := snd Choice Cs
  have projection := fromSlices_poly.comp (phases.prod context.fst'.snd')
  have availablePlan := ((ports.comp context).prod phases).prod (const (encOut := B) true)
  have summarized := (snd ChoiceWith encRegionalPlan).prod (const (encOut := B) false)
  have keep : ComputableInPolyTime
      (fun p : ((Names × Names) × Option (List (CNF Nat))) × List (CNF Nat) =>
        match fromSlices p.2 p.1.1.2 with
        | none => ((zeroUnits p.1.1.2,p.2),true)
        | some r => (r,false)) ChoiceWith tagged := by
    refine (optionElimWithInput (body := fun (_ : ((Names × Names) × Option (List (CNF Nat))) ×
      List (CNF Nat)) r => (r,false)) projection availablePlan summarized).of_enc_eq ?_
    intro p
    cases h : fromSlices p.2 p.1.1.2 <;> simp only [Function.comp_apply,h,Option.elim_none,Option.elim_some] <;> rfl
  refine (optionElimWithInput (body := fun (p : (Names × Names) × Option (List (CNF Nat))) bs =>
      match fromSlices bs p.1.2 with
      | none => ((zeroUnits p.1.2,bs),true)
      | some r => (r,false)) (snd Inputs MaybePhases) defaultPlan keep).of_enc_eq ?_
  rintro ⟨⟨b,ports⟩,phases⟩
  cases phases <;> rfl

theorem completeLocal_poly : ComputableInPolyTime
    (fun p : (Names × Names) × Option (List (CNF Nat)) => completeLocal p.1.1 p.1.2 p.2)
    Choice encRegionalPlan := by
  unfold completeLocal
  exact (fst encRegionalPlan B).comp classifyLocal_poly

theorem atRegion_poly : ComputableInPolyTime (fun p : Parts × Names => atRegion p.1 p.2)
    (encPair P Ns) Z := by
  let part := fst P Ns
  let b := snd P Ns
  let names := (CNF.computableInPolyTime_distinctVars N).comp part.fst'
  let ports := boundary_poly.comp (names.prod b)
  let body := TwoTerminal.localRows_poly.comp (part.snd'.prod b)
  let cut := (CoverSearch.plan_poly 1).comp body
  unfold atRegion
  exact b.prod (completeLocal_poly.comp ((b.prod ports).prod cut))

theorem prepare_poly : ComputableInPolyTime prepare P Result := by
  have plans := mapWithInput (f := atRegion) (sourceRegions_poly.comp (snd C C)) atRegion_poly
  let hull := map ((snd Ns encRegionalPlan).fst')
  let core := listAppend' (fst C C) ((flatten R).comp (hull.comp plans))
  unfold prepare
  exact core.prod plans

theorem found_poly : ComputableInPolyTime found C Ns := by
  have width : ComputableInPolyTime CoverSearch.widthThree C B := computableInPolyTime_all_length_le 3
  have prepared : ComputableInPolyTime (fun f => prepare (partition (frame f))) C Result :=
    prepare_poly.comp (partition_poly.comp frame_poly)
  unfold found
  exact (width.comp frame_poly).ite
    (collectBank_poly.comp ((id' (encIn := C)).prod prepared)) (const [])

theorem step_poly : ComputableInPolyTime step C C := by
  have old := Paired.foundWith_poly (CoverSearch.plan_poly 2)
  have names : ComputableInPolyTime combined C Ns := by
    unfold combined
    exact listAppend' old found_poly
  unfold step
  exact UniformAutarky.erase_poly.comp (SeedAutarky.step_poly.prod names)

#print axioms classifyLocal_poly
#print axioms completeLocal_poly
#print axioms atRegion_poly
#print axioms prepare_poly
#print axioms found_poly
#print axioms step_poly

end CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection.Partial
