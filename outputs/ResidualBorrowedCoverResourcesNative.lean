import ResidualBorrowedCoverResourcesSolver
import ResidualBorrowedCoverHornNative
import ResidualChainResourceMatchingNative
import ResidualOrientedLinkMatchingNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 2600000

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev S := encList N
private abbrev O := encOption F
private abbrev E := encPair N F
private abbrev K := encList E
private abbrev G := encPair R GuardImplicationTable.encRows
private abbrev X := encPair F (encPair K G)
private abbrev Q := encPair F K
private abbrev U := encPair R F
private abbrev D := encPair U S
private abbrev V := encPair Y L
private abbrev T := encPair V V
private abbrev Ts := encList T
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J

private theorem positive_row_poly : ComputableInPolyTime positiveRow R B :=
  allWithInput (test := fun (_ : Clause') (l : Literal Nat) => l.2) (id' (encIn := R)) (snd R L).snd'

private theorem legal_row_poly : ComputableInPolyTime legalRow R B :=
  bool_or' positive_row_poly ChainMatching.Resources.negativePair_poly

private theorem groups_poly : ComputableInPolyTime groups F F :=
  filter positive_row_poly

private theorem domains_poly : ComputableInPolyTime domains F (encList (encPair R Y)) :=
  (zipIdx R).comp groups_poly

private theorem pool_poly : ComputableInPolyTime pool F (encList V) :=
  ChoicePair.options_poly.comp domains_poly

theorem tags_poly : ComputableInPolyTime tags F Ts :=
  ChoiceMatching.tags_poly.comp (ChainMatching.Resources.collisionTable_poly.prod pool_poly)

private theorem row_key_poly : ComputableInPolyTime rowKey Y R :=
  cons' (unary_to_binary.prod (const (encOut := B) true)) (const [])

private theorem color_key_poly : ComputableInPolyTime colorKey V R := by
  let lit := (unary_to_binary.comp (fst Y L)).prod (const (encOut := B) true)
  exact cons' lit (cons' (snd Y L) (const []))

private theorem job_poly : ComputableInPolyTime job T J := by
  let x := (fst V V).snd'.fst'
  let l := row_key_poly.comp (fst V V).fst'
  let r := color_key_poly.comp (snd V V)
  exact x.prod (l.prod r)

private theorem pick_tags_poly :
    ComputableInPolyTime (fun ts : List ChoiceMatching.Tag => Matching.pick (Matching.board (ts.map job))) Ts Js :=
  Matching.pick_poly.comp (Matching.board_poly.comp (map job_poly))

theorem matching_poly : ComputableInPolyTime matching F Js :=
  pick_tags_poly.comp tags_poly

private abbrev Payload := Rows × (Clause' × List Nat)
private abbrev Pay := encPair F (encPair R S)
private abbrev Read := encPair R (encPair S S)

private theorem read_selected_poly :
    ComputableInPolyTime (fun p : (Clause' × (List Nat × List Nat)) × Nat =>
      Oriented.readTrail p.1.1 p.1.2.1.contains p.2) (encPair Read N) B := by
  let frame := fst Read N
  let v := snd Read N
  let trail := frame.fst'
  let on := contains trail (v.prod (const (encOut := B) true))
  let off := contains trail (v.prod (const (encOut := B) false))
  let chosen := contains frame.snd'.fst' v
  exact on.ite (const true) (off.ite (const false) chosen)

private theorem read_names_poly :
    ComputableInPolyTime (fun p : Clause' × (List Nat × List Nat) =>
      p.2.2.filter (Oriented.readTrail p.1 p.2.1.contains)) Read S :=
  filterWithInput (test := fun (p : Clause' × (List Nat × List Nat)) v => Oriented.readTrail p.1 p.2.1.contains v)
    (snd R (encPair S S)).snd' read_selected_poly

attribute [local irreducible] Oriented.readTrail domains in
private theorem finish_poly :
    ComputableInPolyTime (fun p : Payload × List Job =>
      if p.2.length = (domains p.1.1).length then
        some (p.1.2.2.filter (Oriented.readTrail p.1.2.1 (p.2.map Prod.fst).contains))
      else none) (encPair Pay Js) (encOption S) := by
  let payload := fst Pay Js
  let selected := snd Pay Js
  let numbers := (map (fst N (encPair R R))).comp selected
  let read := payload.snd'.fst'.prod (numbers.prod payload.snd'.snd')
  let left := (length_list J).comp selected
  let right := (length_list (encPair R Y)).comp (domains_poly.comp payload.fst')
  apply ((beq left right).ite ((optionSome S).comp (read_names_poly.comp read)) (const none)).of_enc_eq
  intro p
  simp [Function.comp_def]

attribute [local irreducible] groups tags jobs ready matching domains tidy binaryReady in
theorem from_resources_poly :
    ComputableInPolyTime (fun p : (Clause' × Rows) × List Nat => fromResources p.1 p.2)
      D (encOption S) := by
  let exam := encPair Pay Ts
  let raw := fst Pay Ts
  let cert := snd Pay Ts
  let q := raw.fst'
  let legal := (allWithInput (test := fun (_ : Rows) r => legalRow r) id'
    (legal_row_poly.comp (snd F R))).comp q
  let verified := ChoiceMatching.verified_poly.comp ((ChainMatching.Resources.collisionTable_poly.comp q).prod cert)
  let passed := bool_and' legal verified
  let matchThen := finish_poly.comp (raw.prod (pick_tags_poly.comp cert))
  let withTags := passed.ite matchThen (const none)
  let p := fst U S
  let residue := tidy_poly.comp p.snd'
  let pack := residue.prod (p.fst'.prod (snd U S))
  let withCache := withTags.comp (id'.prod (tags_poly.comp (fst F (encPair R S))))
  let binary := BoundedElimination.close_binary_poly.comp residue
  apply (binary.ite (const none) (withCache.comp pack)).of_enc_eq
  intro p
  simp [fromResources,ready,matching,jobs,Function.comp_def]

attribute [local irreducible] unitRun fromResources in
theorem recover_resources_poly :
    ComputableInPolyTime (fun p : Rows × List Nat => recoverResources p.1 p.2)
      (encPair F S) (encOption S) :=
  from_resources_poly.comp ((unit_run_poly.comp (fst F S)).prod (snd F S))

attribute [local irreducible] query recoverResources attemptCached in
theorem offer_from_poly :
    ComputableInPolyTime (fun p : (Rows × Catalog) × Nat => offerFrom p.1.1 p.1.2 p.2) (encPair Q N) O := by
  let inp := encPair Q N
  let ctx := encPair inp S
  let test : ((Rows × Catalog) × Nat) × List Nat → Entry → Bool := fun p e => p.2.contains e.1
  let cand := (fst inp S).fst'.snd'
  let keep := filterWithInput (test := test) cand (contains (fst ctx E).snd' (snd ctx E).fst')
  let prepared := recover_resources_poly.comp ((id'.prod pivots_poly).comp Choice.query_poly)
  let call := attempt_cached_poly.comp ((fst inp S).fst'.fst'.prod keep)
  let emit : (Rows × Catalog) × Nat → List Nat → Option Rows :=
    fun p vs => attemptCached p.1.1 (chosen p.1.2 vs.contains)
  have runner := optionElimWithInput (body := emit) prepared (const none) call
  apply runner.of_enc_eq
  intro p
  cases h : recoverResources (query p.1.1 p.1.2 p.2) (pivots (query p.1.1 p.1.2 p.2)) <;> simp [offerFrom,h,emit]

attribute [local irreducible] offerFrom selected in
private theorem offer_resource_poly :
    ComputableInPolyTime (fun p : Context × Nat => offerResource p.1 p.2) (encPair X N) O := by
  let args := (fst X N).fst'.prod selected_poly
  exact offer_from_poly.comp (args.prod (snd X N))

attribute [local irreducible] offerResource in
private theorem scan_resource_poly : ComputableInPolyTime scanResource X O := by
  let keys := (map (fst N F)).comp (snd F (encPair K G)).fst'
  exact findSome_poly keys offer_resource_poly

attribute [local irreducible] prepare scanResource in
theorem next_resource_poly : ComputableInPolyTime nextResource F O :=
  scan_resource_poly.comp prepare_poly

attribute [local irreducible] BoundedElimination.next nextResource Oriented.nextHornOrPrior in
theorem next_resource_or_prior_poly : ComputableInPolyTime nextResourceOrPrior F O := by
  let offered := (optionSome F).comp (snd F F)
  have groupMachine := optionElimWithInput (body := fun (_ : Rows) (g : Rows) => some g)
    next_resource_poly Oriented.next_horn_or_prior_poly offered
  have preferred : ComputableInPolyTime (fun f => (nextResource f).orElse fun _ => Oriented.nextHornOrPrior f) F O := by
    apply groupMachine.of_enc_eq
    intro f
    cases nextResource f <;> simp
  have machine := optionElimWithInput (body := fun (_ : Rows) (g : Rows) => some g)
    BoundedElimination.next_poly preferred offered
  apply machine.of_enc_eq
  intro f
  cases h : BoundedElimination.next f <;> simp [nextResourceOrPrior,h]

attribute [local irreducible] nextResourceOrPrior in
theorem resource_step_poly : ComputableInPolyTime resourceStep F F :=
  optionGetDWithInput next_resource_or_prior_poly id'

private def boundedState (root : Rows) (_ : Nat) (state : Rows) : Prop :=
  state.length ≤ root.length ∧ state.vars ⊆ root.vars ∧ (state = root ∨ narrow state = true)

private theorem preserve_bound {root f : Rows} {k : Nat} (prev : boundedState root k f) :
    boundedState root (k + 1) (resourceStep f) := by
  obtain ⟨count,names,shape⟩ := prev
  obtain ⟨_,short,sub,conforms⟩ := resource_step_invariants f
  refine ⟨short.trans count,fun _ used => names (sub used),?_⟩
  rcases conforms with same | thin
  · rw [same]
    exact shape
  · exact Or.inr thin

theorem resource_close_poly : ComputableInPolyTime resourceClose F F :=
  (iterate_spec ((length_list N).comp pivots_poly) id' resource_step_poly boundedState
    (fun _ => ⟨le_rfl,fun _ h => h,Or.inl rfl⟩) (fun _ _ _ _ => preserve_bound)
    BoundedElimination.state_bound_poly (fun _ _ _ _ h => BoundedElimination.state_bits_bound h.1 h.2.1 h.2.2)).1

attribute [local irreducible] resourceClose binaryReady in
theorem try_raw_poly (rankCap localCap : Nat) : ComputableInPolyTime (tryRaw rankCap localCap) F (encOption B) := by
  let binary := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp resource_close_poly)
  let fallback := (Reachable.tryCNF_poly rankCap localCap).comp resource_close_poly
  exact (BoundedElimination.close_binary_poly.comp resource_close_poly).ite binary fallback








#print axioms tags_poly
#print axioms matching_poly
#print axioms from_resources_poly
#print axioms recover_resources_poly
#print axioms offer_from_poly
#print axioms next_resource_poly
#print axioms next_resource_or_prior_poly
#print axioms resource_step_poly
#print axioms resource_close_poly
#print axioms try_raw_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources
