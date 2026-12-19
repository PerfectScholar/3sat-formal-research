import ResidualProbeSharedSeedPairCoverFactoredPartial
import ResidualProbeSharedSeedPairCoverFactoredRewriteNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery)
open DemandUnions (Names)
open FactoredRewrite (RawFactor Bundle)

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encPair (encPair Es Es) N
private abbrev R := encPair W Ns
private abbrev C := encPair Ns N
private abbrev Q := encPair N (encList C)
private abbrev RF := encPair Ns Q
private abbrev RFS := encList RF
private abbrev ORF := encOption RF
private abbrev Ls := encList (encPair N C)
private abbrev F := encPair Ns (encPair N Ls)
private abbrev Fs := encList F
private abbrev Output := encPair Ns Fs
private abbrev OW := encOption W

set_option maxHeartbeats 1250000

private theorem accept_poly : ComputableInPolyTime
    (fun p : (WeightedQuery × Names) × CoverFrontier.PricedChoices =>
      if p.2.2.length < p.1.2.length then some (p.1.2,p.2) else none) (encPair R Q) ORF := by
  let left := (fst R Q).snd'
  let right := snd R Q
  let shrinks := unary_lt' ((length_list C).comp right.snd') ((length_list N).comp left)
  apply (shrinks.ite ((optionSome RF).comp (left.prod right)) (const none)).of_enc_eq
  intro p
  by_cases fit : p.2.2.length < p.1.2.length <;> simp [fit]

attribute [local irreducible] ProfitDemand.prepare

theorem selectPart_poly :
    ComputableInPolyTime (fun p : WeightedQuery × Names => selectPart p.1 p.2) R ORF := by
  apply (optionElimWithInput (body := fun (p : WeightedQuery × Names) price =>
    if price.2.length < p.2.length then some (p.2,price) else none)
    ProfitDemand.prepare_poly (const none) accept_poly).of_enc_eq
  intro p
  cases h : ProfitDemand.prepare p.1 p.2 <;> simp [selectPart,h]

attribute [local irreducible] selectPart CoverAdditive.parts

theorem select_poly :
    ComputableInPolyTime (fun p : WeightedQuery × Names => select p.1 p.2) R RFS := by
  have blocks : ComputableInPolyTime (fun p : WeightedQuery × Names => CoverAdditive.parts p.1.1.1 p.2)
      R (encList Ns) := CoverAdditive.parts_poly.comp ((fst W Ns).fst'.fst'.prod (snd W Ns))
  have one : ComputableInPolyTime
      (fun p : (WeightedQuery × Names) × Names => selectPart p.1.1 p.2) (encPair R Ns) ORF :=
    selectPart_poly.comp ((fst R Ns).fst'.prod (snd R Ns))
  have listOf : ComputableInPolyTime (Option.toList (α := RawFactor)) ORF RFS := by
    apply (optionElimWithInput (body := fun (_ : Option RawFactor) x => [x]) (id' (encIn := ORF))
      (const (encOut := RFS) []) (cons' (snd ORF RF) (const []))).of_enc_eq
    intro o
    cases o <;> rfl
  apply (flatMapWithInput (f := fun (p : WeightedQuery × Names) xs =>
    (selectPart p.1 xs).toList) blocks (listOf.comp one)).of_enc_eq
  intro p
  rw [select,List.filterMap_eq_flatMap_toList]

private theorem removed_poly :
    ComputableInPolyTime (fun ps : List RawFactor => (ps.map Prod.fst).flatten) RFS Ns :=
  (ComputableInPolyTime.flatten N).comp (map (fst Ns Q))

attribute [local irreducible] select FactoredRewrite.annotate

theorem compile_poly :
    ComputableInPolyTime (fun p : WeightedQuery × Names => compile p.1 p.2) R Output := by
  let plain := snd W RFS
  let labels := FactoredRewrite.annotate_poly
  exact (((removed_poly.comp plain).prod labels).comp ((fst W Ns).prod select_poly)).of_enc_eq
    (fun _ => rfl)

attribute [local irreducible] compile FactoredRewrite.emit

theorem offer_poly : ComputableInPolyTime (fun p : WeightedQuery × Names => offer p.1 p.2) R OW := by
  let q := fst W Ns
  let xs := snd W Ns
  let clean := q.prod ((AutarkyProfile.dedup_poly N).comp xs)
  let active := CoverFrontier.contained_poly.comp (xs.prod (vertices_poly.comp q.fst'.fst'))
  let packet := snd W Output
  let empty := (listIsEmpty' N).comp packet.fst'
  let emit := FactoredRewrite.emit_poly.comp (((fst W Output).prod packet.fst').prod packet.snd')
  let send := empty.ite (const none) ((optionSome W).comp emit)
  exact ((active.ite (send.comp (q.prod compile_poly)) (const none)).comp clean).of_enc_eq
    (fun _ => rfl)

private theorem atBoundary_poly :
    ComputableInPolyTime (fun p : WeightedQuery × Names => atBoundary p.1 p.2) R OW :=
  offer_poly.comp ((fst W Ns).prod FactoredRewrite.pickRegion_poly)

theorem discover_poly (width : Nat) : ComputableInPolyTime (discover width) W OW :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := atBoundary)
    ((CoverPlateau.regions_poly width).comp (vertices_poly.comp (fst (encPair Es Es) N).fst'))
    atBoundary_poly

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial
