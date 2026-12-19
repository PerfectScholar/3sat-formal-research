import ResidualWideRelativePairCut

namespace CanonicalResidual.WideRelativeCompletion.PairCut

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open Entry.Exterior (Batch collect collect_poly)
open TwoTerminal (bits)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Nss := encList Ns
private abbrev R := BatchBinary.encRow
private abbrev Rs := encList R
private abbrev Rep := encPair Ns (encPair Rs Rs)
private abbrev Reps := encList Rep
private abbrev C := encCNF
private abbrev T := encPair C Reps
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev P := encPair N N
private abbrev V := encPair B B
private abbrev D := encPair P Nss
private abbrev Ds := encList D
private abbrev O := encOption B
private abbrev Os := encList O

set_option maxHeartbeats 1600000

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem catalogue_for_poly : ComputableInPolyTime catalogueFor C Ds := by
  let Q := encPair C P
  let U := encPair encUnary Ds
  let each : ComputableInPolyTime (fun q : CNF Nat × Cut.Pins => (q.2,Cut.regions q)) Q D :=
    (snd C P).prod Cut.regions_poly
  let pairs := Ordered.ordered_pairs_poly.comp (CNF.computableInPolyTime_distinctVars N)
  let offers := mapWithInput (f := fun f p => (p,Cut.regions (f,p))) pairs each
  let original := (length_list Ns).comp regions_poly
  let many := (length_list Ns).comp (snd U D).snd'
  let test := unary_lt' (fst U D).fst' many
  let keep := filterWithInput (test := fun (u : Nat × List Proposal) (d : Proposal) =>
    Decidable.decide (u.1 < d.2.length)) (snd encUnary Ds) test
  exact keep.comp (original.prod offers)

theorem catalogue_poly : ComputableInPolyTime catalogue T Ds :=
  catalogue_for_poly.comp Components.scaffold_poly

theorem literals_poly :
    ComputableInPolyTime (fun q : Cut.Pins × Cut.Bits => literals q.1 q.2) (encPair P V) R := by
  let pos := fst P V
  let value := snd P V
  exact cons' (pos.fst'.prod value.fst') (cons' (pos.snd'.prod value.snd') (const (encOut := R) []))

theorem phase_poly :
    ComputableInPolyTime (fun q : (Batch × Cut.Pins) × Cut.Bits => phase q.1.1 q.1.2 q.2)
      (encPair (encPair T P) V) T :=
  SharedPivot.Condition.restrict_poly.comp ((fst (encPair T P) V).fst'.prod
    (literals_poly.comp ((fst (encPair T P) V).snd'.prod (snd (encPair T P) V))))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem in_phase_poly (rankCap : Nat) :
    ComputableInPolyTime (fun q : (Batch × Proposal) × Cut.Bits => inPhase rankCap q.1.1 q.1.2 q.2)
      (encPair (encPair T D) V) O := by
  let Q := encPair (encPair T D) V
  let input := fst (encPair T D) V
  let proposal := input.snd'
  have conditioned : ComputableInPolyTime
      (fun q : (Batch × Proposal) × Cut.Bits => phase q.1.1 q.1.2.1 q.2) Q T :=
    phase_poly.comp ((input.fst'.prod proposal.fst').prod (snd (encPair T D) V))
  have selected : ComputableInPolyTime
      (fun q : (Batch × Proposal) × Cut.Bits => [] :: q.1.2.2) Q Nss :=
    cons' (const (encOut := Ns) []) proposal.snd'
  have args : ComputableInPolyTime (fun q : (Batch × Proposal) × Cut.Bits =>
      (phase q.1.1 q.1.2.1 q.2, [] :: q.1.2.2)) Q (encPair T Nss) := conditioned.prod selected
  exact ((Components.solve_with_poly rankCap).comp args).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem try_plan_poly (rankCap : Nat) :
    ComputableInPolyTime (fun q : Batch × Proposal => tryPlan rankCap q.1 q.2) (encPair T D) O := by
  have replies : ComputableInPolyTime (fun q : Batch × Proposal => bits.map (inPhase rankCap q.1 q.2))
      (encPair T D) Os :=
    mapWithInput (f := fun (q : Batch × Proposal) b => inPhase rankCap q.1 q.2 b)
      (const (encOut := encList V) bits) (in_phase_poly rankCap)
  exact Articulation.Disjoin.either_poly.comp replies

theorem scan_poly (rankCap : Nat) : ComputableInPolyTime (scan rankCap) T O :=
  findSome_poly catalogue_poly (try_plan_poly rankCap)

theorem decide_poly (rankCap : Nat) : ComputableInPolyTime (decide rankCap) T O :=
  BinaryTorsoPath.Mixed.orElse_poly (Articulation.scan_poly rankCap)
    (BinaryTorsoPath.Mixed.orElse_poly (scan_poly rankCap) (Components.decide_poly rankCap))

theorem attempt_poly (rankCap phaseCap : Nat) : ComputableInPolyTime (attempt rankCap phaseCap) M O :=
  (optionElimWithInput (body := fun (_ : State) q => decide rankCap q)
    (collect_poly rankCap phaseCap) (const (encOut := O) none)
    ((decide_poly rankCap).comp (snd M T))).of_enc_eq
    (fun s => by unfold attempt; cases collect rankCap phaseCap s <;> rfl)

end CanonicalResidual.WideRelativeCompletion.PairCut
