import ResidualBorrowedCoverObstructions
import ResidualBorrowedCoverObstructionsSolver
import ResidualBorrowedCoverResourcesNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.Obstructions

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 650000

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev F := encCNF
private abbrev L := BatchBinary.encLit
private abbrev V := encPair Y L
private abbrev Vs := encList V
private abbrev O := encOption Vs
private abbrev P := encPair F Vs
private abbrev Q := encPair P V
private abbrev D := encPair P (encPair V V)
private abbrev Input := (Rows × List Pick) × (Pick × Pick)

private theorem open_end_poly :
    ComputableInPolyTime (fun p : Input => openEnd p.1.1 p.2.1 p.2.2) D B := by
  let ends := snd P (encPair V V)
  let first := ends.fst'
  let last := ends.snd'
  have different := bool_not.comp (beq first.fst' last.fst')
  have compatible := ChoicePath.compatible_poly.comp ((fst P (encPair V V)).fst'.prod
    (first.snd'.prod last.snd'))
  exact bool_and' different compatible

private theorem adjacent_poly :
    ComputableInPolyTime (fun p : (Rows × List Pick) × Pick => adjacent p.1.1 p.1.2 p.2) Q Vs :=
  filterWithInput (test := fun (p : (Rows × List Pick) × Pick) z => ChoiceMatching.conflict p.1.1 p.2 z)
    (fst P V).snd' (ChoiceMatching.conflict_poly.comp
      (((fst Q V).fst'.fst'.prod (fst Q V).snd').prod (snd Q V)))

private theorem walk_poly (k : Nat) :
    ComputableInPolyTime (fun p : Input => walk p.1.1 p.1.2 p.2.1 k p.2.2) D O := by
  induction k with
  | zero =>
    have single := cons' (snd P (encPair V V)).snd' (const [])
    exact open_end_poly.ite ((optionSome Vs).comp single) (const none)
  | succ k loop =>
    let frame := fst D V
    let scan := adjacent_poly.comp ((fst P (encPair V V)).prod (snd P (encPair V V)).snd')
    let call := loop.comp (frame.fst'.prod (frame.snd'.fst'.prod (snd D V)))
    let extendPath := cons' (fst (encPair D V) Vs).fst'.snd'.snd' (snd (encPair D V) Vs)
    let offer := optionMapWithInput (f := fun (p : Input × Pick) r => p.1.2.2 :: r) call extendPath
    exact findSome_poly scan offer

private theorem from_start_poly :
    ComputableInPolyTime (fun p : (Rows × List Pick) × Pick => fromStart p.1.1 p.1.2 p.2) Q O := by
  let expand := (fst P V).prod ((snd P V).prod (snd P V))
  apply (optionElimWithInput (body := fun _ r => some r) ((walk_poly 2).comp expand)
    ((walk_poly 3).comp expand) ((optionSome Vs).comp (snd Q Vs))).of_enc_eq
  intro p
  cases found : walk p.1.1 p.1.2 p.2 2 p.2 <;> simp only [fromStart,Function.comp_apply,found,Option.elim,Option.orElse]

theorem witness_poly :
    ComputableInPolyTime (fun p : Rows × List Pick => witness p.1 p.2) P O :=
  findSome_poly (snd F Vs) from_start_poly

#print axioms witness_poly

private abbrev R := BatchBinary.encRow
private abbrev S := encList N
private abbrev OS := encOption S
private abbrev E := encPair N B
private abbrev C := encPair F E
private abbrev Payload := Rows × (Rows × List Pick)
private abbrev EncPayload := encPair F P

private theorem candidates_poly :
    ComputableInPolyTime (fun p : Rows × List Pick => candidateNames p.1 p.2) P S := by
  have names := AutarkyProfile.dedup_poly N |>.comp (map (snd Y L).fst')
  exact optionElimWithInput (body := fun _ path => varsOf path) witness_poly (const [])
    (names.comp (snd P Vs))

private theorem erase_poly :
    ComputableInPolyTime (fun p : List Pick × Nat => erase p.1 p.2) (encPair Vs N) Vs := by
  let input := encPair Vs N
  exact filterWithInput (test := fun (p : List Pick × Nat) d => d.2.1 != p.2) (fst Vs N)
    (bool_not.comp (beq (snd input V).snd'.fst' (fst input V).snd'))

private theorem erases_to_class_poly :
    ComputableInPolyTime (fun p : (Rows × List Pick) × Nat => erasesToClass p.1.1 p.1.2 p.2)
      (encPair P N) B := by
  let inp := fst P N
  let kept := erase_poly.comp (inp.snd'.prod (snd P N))
  exact ChoiceMatching.verified_poly.comp (inp.fst'.prod
    (ChoiceMatching.tags_poly.comp (inp.fst'.prod kept)))

private theorem leaf_poly : ComputableInPolyTime leaf F OS := by
  let args := id'.prod pivots_poly
  apply (optionElimWithInput (body := fun _ r => some r) (Choice.recover_poly.comp args)
    (recover_resources_poly.comp args) ((optionSome S).comp (snd F S))).of_enc_eq
  intro g
  cases found : Choice.recover g (pivots g) <;> simp only [leaf,Function.comp_apply,found,Option.elim,Option.orElse]

private theorem lift_branch_poly :
    ComputableInPolyTime (fun p : (Rows × (Nat × Bool)) × List Nat =>
      liftBranch p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair C S) S := by
  let data := encPair C S
  let frame := fst data N
  let v := snd data N
  let phase := frame.fst'.snd'
  let pick := (beq v phase.fst').ite phase.snd' (contains frame.snd' v)
  exact filterWithInput
    (test := fun (p : (Rows × (Nat × Bool)) × List Nat) x => if x = p.1.2.1 then p.1.2.2 else p.2.contains x)
    (pivots_poly.comp (fst C S).fst') (pick.of_enc_eq (by intro p; simp))

private theorem branch_poly :
    ComputableInPolyTime (fun p : Rows × (Nat × Bool) => branch p.1 p.2.1 p.2.2) C OS :=
  optionMapWithInput (f := fun (p : Rows × (Nat × Bool)) vs => liftBranch p.1 p.2.1 p.2.2 vs)
    (leaf_poly.comp TwoTerminal.restrict_poly) lift_branch_poly

private theorem try_name_poly :
    ComputableInPolyTime (fun p : Payload × Nat => tryName p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair EncPayload N) OS := by
  let inp := fst EncPayload N
  let v := snd EncPayload N
  let run (b : Bool) := branch_poly.comp (inp.fst'.prod (v.prod (const b)))
  have solve := optionElimWithInput (body := fun _ r => some r) (run false) (run true)
    ((optionSome S).comp (snd (encPair EncPayload N) S))
  apply ((erases_to_class_poly.comp (inp.snd'.prod v)).ite solve (const none)).of_enc_eq
  intro p
  cases found : branch p.1.1 p.2 false <;> simp only [tryName,Function.comp_apply,found,Option.elim,Option.orElse]

private theorem positive_poly : ComputableInPolyTime positiveRow R B :=
  allWithInput (test := fun (_ : Clause') (l : Literal Nat) => l.2)
    (id' (encIn := R)) (snd R L).snd'

private theorem legal_poly : ComputableInPolyTime (fun r : Rows => r.all legalRow) F B :=
  allWithInput (test := fun (_ : Rows) row => legalRow row) id'
    ((bool_or' positive_poly ChainMatching.Resources.negativePair_poly).comp (snd F R))

private theorem pool_polynomial : ComputableInPolyTime pool F Vs :=
  ChoicePair.options_poly.comp ((zipIdx R).comp (filter positive_poly))

attribute [local irreducible] candidateNames tryName legalRow pool in
theorem try_residual_poly : ComputableInPolyTime tryResidual F OS := by
  let data := id'.prod (ChainMatching.Resources.collisionTable_poly.prod pool_polynomial)
  let scan := findSome_poly (offer := fun (p : Payload) v => tryName p.1 p.2.1 p.2.2 v)
    (candidates_poly.comp (snd F P)) try_name_poly
  exact legal_poly.ite (scan.comp data) (const none)

private abbrev Read := encPair R (encPair S S)

private theorem restore_poly :
    ComputableInPolyTime (fun p : Clause' × (List Nat × List Nat) => restore p.1 p.2.1 p.2.2) Read S := by
  let frame := fst Read N
  let v := snd Read N
  let on := contains frame.fst' (v.prod (const (encOut := B) true))
  let off := contains frame.fst' (v.prod (const (encOut := B) false))
  let selected := contains frame.snd'.snd' v
  let read := on.ite (const true) (off.ite (const false) selected)
  exact filterWithInput (test := fun (p : Clause' × (List Nat × List Nat)) x =>
    Oriented.readTrail p.1 p.2.2.contains x) (snd R (encPair S S)).fst' read

attribute [local irreducible] unitRun tidy in
theorem recover_obstruction_poly :
    ComputableInPolyTime (fun p : Rows × List Nat => recoverObstruction p.1 p.2) (encPair F S) OS := by
  let U := encPair R F
  let H := encPair U S
  let data := (unit_run_poly.comp (fst F S)).prod (snd F S)
  let bodyFrame := fst H S
  let output := restore_poly.comp (bodyFrame.fst'.fst'.prod (bodyFrame.snd'.prod (snd H S)))
  let trial := try_residual_poly.comp (tidy_poly.comp (fst U S).snd')
  exact (optionMapWithInput (f := fun (p : (Clause' × Rows) × List Nat) vs => restore p.1.1 p.2 vs)
    trial output).comp data

private abbrev OF := encOption F
private abbrev EntryEncoding := encPair N F
private abbrev K := encList EntryEncoding
private abbrev CatalogSeed := encPair F K
private abbrev G := encPair R GuardImplicationTable.encRows
private abbrev X := encPair F (encPair K G)

attribute [local irreducible] query recoverObstruction attemptCached in
theorem offer_from_poly :
    ComputableInPolyTime (fun p : (Rows × Catalog) × Nat => offerFrom p.1.1 p.1.2 p.2) (encPair CatalogSeed N) OF := by
  let inp := encPair CatalogSeed N
  let ctx := encPair inp S
  let test : ((Rows × Catalog) × Nat) × List Nat → Entry → Bool := fun p e => p.2.contains e.1
  let cand := (fst inp S).fst'.snd'
  let keep := filterWithInput (test := test) cand (contains (fst ctx EntryEncoding).snd' (snd ctx EntryEncoding).fst')
  let prepared := recover_obstruction_poly.comp ((id'.prod pivots_poly).comp Choice.query_poly)
  let call := attempt_cached_poly.comp ((fst inp S).fst'.fst'.prod keep)
  let emit : (Rows × Catalog) × Nat → List Nat → Option Rows :=
    fun p vs => attemptCached p.1.1 (chosen p.1.2 vs.contains)
  have runner := optionElimWithInput (body := emit) prepared (const none) call
  apply runner.of_enc_eq
  intro p
  cases h : recoverObstruction (query p.1.1 p.1.2 p.2) (pivots (query p.1.1 p.1.2 p.2)) <;>
    simp only [offerFrom,Function.comp_apply,h,emit,Option.elim,Option.bind]

attribute [local irreducible] offerFrom selected in
private theorem offer_poly :
    ComputableInPolyTime (fun p : Context × Nat => offer p.1 p.2) (encPair X N) OF := by
  let args := (fst X N).fst'.prod selected_poly
  exact offer_from_poly.comp (args.prod (snd X N))

attribute [local irreducible] offer in
private theorem scan_poly : ComputableInPolyTime scan X OF := by
  let keys := (map (fst N F)).comp (snd F (encPair K G)).fst'
  exact findSome_poly (offer := offer) keys offer_poly

attribute [local irreducible] prepare scan in
theorem next_obstruction_poly : ComputableInPolyTime nextObstruction F OF :=
  scan_poly.comp prepare_poly

#print axioms next_obstruction_poly

#print axioms try_residual_poly
#print axioms recover_obstruction_poly


end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.Obstructions
