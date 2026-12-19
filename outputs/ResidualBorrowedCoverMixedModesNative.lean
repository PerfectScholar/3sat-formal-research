import ResidualBorrowedCoverMixedModesSolver
import ResidualBorrowedCoverMixedModesProjectionNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (lookup lookup_poly)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build encOracle build_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 1100000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J
private abbrev Es := encList (encPair N N)
private abbrev Ns := encList N
private abbrev Q := encPair F (encPair Ns Js)
private abbrev Pick := encOption Js
private abbrev M := encPair Pick Pick
private abbrev E := encPair N (encOption M)
private abbrev Plan := encList E
private abbrev FC := encPair F Plan
private abbrev Out := encOption (encOption Ns)
private abbrev O := encOracle
private abbrev Partition := encPair Q Plan
private abbrev Reduction := encPair Partition O
private abbrev Boundary := encPair Partition Ns
private abbrev Stage := encPair Partition F
private abbrev Work := encPair Stage O
private abbrev Decode := encPair Stage Ns

attribute [local irreducible] modePlan in
private theorem admitted_poly : ComputableInPolyTime admitted Q Plan :=
  filterWithInput (test := fun (_ : Query) (e : Entry) => e.2.isSome) mode_plan_poly
    (optionIsSome (snd Q E).snd')

attribute [local irreducible] resourceLabels lookup in
theorem outside_rows_poly :
    ComputableInPolyTime (fun p : Query × List Entry => outsideRows p.1 p.2) Partition Ns := by
  let input := fst Partition N
  let q := input.fst'
  let name := snd Partition N
  let hidden := (map (fst N (encOption M))).comp input.snd'
  let ls := resource_labels_poly.comp q
  let owner := lookup_poly.comp (ls.prod name)
  exact filterWithInput (test := fun (p : Query × List Entry) r =>
    !(p.2.map Prod.fst).contains (lookup (resourceLabels p.1) r)) (fst Q Plan).snd'.fst'
    (bool_not.comp (contains hidden owner))

attribute [local irreducible] outsideRows localJobs in
private theorem exterior_poly :
    ComputableInPolyTime (fun p : Query × List Entry => exterior p.1 p.2) Partition Js :=
  local_jobs_poly.comp (outside_rows_poly.prod (fst Q Plan).snd'.snd')

attribute [local irreducible] interfaceFor exterior outsideRows in
theorem reduced_query_poly :
    ComputableInPolyTime (fun p : (Query × List Entry) × Oracle => reducedQuery p.1.1 p.1.2 p.2)
      Reduction Q := by
  let x := fst Partition O
  let table := x.fst'.fst'
  let offered := interface_for_poly.comp ((x.snd'.prod table).prod ((snd Partition O).prod (exterior_poly.comp x)))
  exact offered.fst'.prod ((outside_rows_poly.comp x).prod offered.snd')

attribute [local irreducible] nameMask in
private theorem recovery_pins_poly :
    ComputableInPolyTime (fun p : (Query × List Entry) × List Nat => recoveryPins p.1.1 p.1.2 p.2)
      Boundary R := by
  let root := (fst Boundary N).fst'
  let v := snd Boundary N
  let call := name_mask_poly.comp ((root.fst'.fst'.prod root.snd').prod v)
  exact flatMapWithInput (f := fun (p : (Query × List Entry) × List Nat) v => nameMask p.1.1.1 p.1.2 v)
    (snd Partition Ns) call

private theorem use_mode_poly :
    ComputableInPolyTime (fun p : Modes × Bool => useMode p.1 p.2) (encPair M B) Pick :=
  (snd M B).ite (fst M B).snd' (fst M B).fst'

attribute [local irreducible] useMode in
private theorem read_option_poly :
    ComputableInPolyTime (fun p : Entry × Bool => readOption p.1 p.2) (encPair E B) Pick := by
  let input := encPair E B
  let body := use_mode_poly.comp ((snd input M).prod (fst input M).snd')
  let out := optionElimWithInput (body := fun (p : Entry × Bool) m => useMode m p.2)
    (fst E B).snd' (const none) body
  apply out.of_enc_eq
  intro p
  change Pick (p.1.2.bind fun m => useMode m p.2) =
    Pick (Option.elim p.1.2 none fun m => useMode m p.2)
  cases p.1.2 <;> rfl

attribute [local irreducible] TwoSAT.assignment readOption in
private theorem read_assignment_poly :
    ComputableInPolyTime (fun p : Rows × Entry => readMode (TwoSAT.assignment p.1) p.2)
      (encPair F E) Js := by
  let e := snd F E
  let bit := TwoSAT.computableInPolyTime_assignment.comp ((fst F E).prod e.fst')
  exact optionGetDWithInput (read_option_poly.comp (e.prod bit)) (const [])

attribute [local irreducible] TwoSAT.assignment readMode in
private theorem recover_values_poly :
    ComputableInPolyTime (fun p : Rows × List Entry =>
      (assembled p.2 (TwoSAT.assignment p.1)).map Prod.fst) FC Ns := by
  let e := snd FC E
  let problem := (fst FC E).fst'
  let picks := flatMapWithInput (f := fun (p : Rows × List Entry) e => readMode (TwoSAT.assignment p.1) e)
    (snd F Plan) (read_assignment_poly.comp (problem.prod e))
  exact (map (fst N (encPair R R))).comp picks

private theorem units_poly : ComputableInPolyTime modePinUnits R F :=
  map (cons' (id' (encIn := L)) (const []))

attribute [local irreducible] recoveryPins assembled TwoSAT.assignment in
theorem recover_names_poly :
    ComputableInPolyTime (fun p : ((Query × List Entry) × Rows) × List Nat =>
      recoverNames p.1.1.1 p.1.1.2 p.1.2 p.2) Decode Ns := by
  let input := fst Stage Ns
  let vs := snd Stage Ns
  let pins := recovery_pins_poly.comp (input.fst'.prod vs)
  let full := listAppend' input.snd' (units_poly.comp pins)
  let inside := recover_values_poly.comp (full.prod input.fst'.snd')
  exact listAppend' vs inside

attribute [local irreducible] recoverNames runWithModes reducedQuery in
private theorem finish_mixed_poly :
    ComputableInPolyTime (fun p : ((Query × List Entry) × Rows) × Oracle =>
      finishMixed p.1.1.1 p.1.1.2 p.1.2 p.2) Work Out := by
  let root := fst Stage O
  let o := snd Stage O
  let outside := run_with_modes_poly.comp (reduced_query_poly.comp (root.fst'.prod o))
  let option := snd Work (encOption Ns)
  let request := (fst (encPair Work (encOption Ns)) Ns).fst'.fst'
  let values := snd (encPair Work (encOption Ns)) Ns
  let lifted := recover_names_poly.comp (request.prod values)
  let done := (optionSome (encOption Ns)).comp ((optionSome Ns).comp lifted)
  let recover := optionElimWithInput
    (body := fun (p : (((Query × List Entry) × Rows) × Oracle) × Option (List Nat)) vs =>
      some (some (recoverNames p.1.1.1.1 p.1.1.1.2 p.1.1.2 vs)))
    option (const (encOut := Out) (some none)) done
  have second : ComputableInPolyTime
      (fun (p : (((Query × List Entry) × Rows) × Oracle) × Option (List Nat)) =>
        match p.2 with
        | none => some none
        | some vs => some (some (recoverNames p.1.1.1.1 p.1.1.1.2 p.1.1.2 vs)))
      (encPair Work (encOption Ns)) Out := by
    apply recover.of_enc_eq
    intro p
    cases p.2 <;> rfl
  let reply := optionElimWithInput (body := fun (p : ((Query × List Entry) × Rows) × Oracle) r =>
    match r with
    | none => some none
    | some vs => some (some (recoverNames p.1.1.1 p.1.1.2 p.1.2 vs)))
    outside (const none) second
  have choose : ComputableInPolyTime
      (fun (p : ((Query × List Entry) × Rows) × Oracle) =>
        match runWithModes (reducedQuery p.1.1.1 p.1.1.2 p.2) with
        | none => none
        | some none => some none
        | some (some vs) => some (some (recoverNames p.1.1.1 p.1.1.2 p.1.2 vs))) Work Out := by
    apply reply.of_enc_eq
    intro p
    change Out (match runWithModes (reducedQuery p.1.1.1 p.1.1.2 p.2) with
      | none => none
      | some none => some none
      | some (some vs) => some (some (recoverNames p.1.1.1 p.1.1.2 p.1.2 vs))) =
        Out (Option.elim (runWithModes (reducedQuery p.1.1.1 p.1.1.2 p.2)) none fun r =>
          match r with
          | none => some none
          | some vs => some (some (recoverNames p.1.1.1 p.1.1.2 p.1.2 vs)))
    cases runWithModes (reducedQuery p.1.1.1 p.1.1.2 p.2) with
    | none => rfl
    | some r => cases r <;> rfl
  exact o.fst'.ite (const (some none)) choose

attribute [local irreducible] admitted compileModes runWithModes finishMixed build in
theorem run_mixed_poly : ComputableInPolyTime runMixed Q Out := by
  let q := fst Q Plan
  let p := snd Q Plan
  let base := compile_modes_poly.comp (q.fst'.prod p)
  let stage := id'.prod base
  let ask := finish_mixed_poly.comp (stage.prod (build_poly.comp base))
  let old := run_with_modes_poly.comp q
  have empty : ComputableInPolyTime (fun p : Query × List Entry => p.2.isEmpty) Partition B :=
    (beq (snd Q Plan) (const (encOut := Plan) [])).of_enc_eq (fun ⟨_,xs⟩ => by cases xs <;> rfl)
  let reply := optionElimWithInput (body := fun (_ : Query × List Entry) r => some r)
    ask old ((optionSome (encOption Ns)).comp (snd Partition (encOption Ns)))
  have select : ComputableInPolyTime
      (fun p : Query × List Entry =>
        let f := compileModes p.1.1 p.2
        match finishMixed p.1 p.2 f (build f) with
        | none => runWithModes p.1
        | some result => some result) Partition Out := by
    apply reply.of_enc_eq
    intro p
    let f := compileModes p.1.1 p.2
    change Out (match finishMixed p.1 p.2 f (build f) with
      | none => runWithModes p.1
      | some result => some result) =
        Out (Option.elim (finishMixed p.1 p.2 f (build f)) (runWithModes p.1) some)
    cases finishMixed p.1 p.2 f (build f) <;> rfl
  exact (empty.ite old select).comp (id'.prod admitted_poly)

private theorem count_poly : ComputableInPolyTime (fun f : Rows => (domains f).length) F Y :=
  ((length_list N).comp inventory_poly).of_enc_eq (fun _ => by simp)

attribute [local irreducible] runMixed close catalogue in
theorem solve_mixed_poly : ComputableInPolyTime solveMixed F Out := by
  let table := ChainMatching.Resources.collisionTable_poly
  let prepared := (table.prod count_poly).prod catalogue_poly
  let live := close_poly.comp prepared
  exact legal_poly.ite (run_mixed_poly.comp (table.prod (inventory_poly.prod live))) (const none)

#print axioms outside_rows_poly
#print axioms reduced_query_poly
#print axioms recover_names_poly
#print axioms run_mixed_poly
#print axioms solve_mixed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed
