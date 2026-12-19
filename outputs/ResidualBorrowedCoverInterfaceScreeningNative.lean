import ResidualBorrowedCoverInterfaceScreening

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (lookup lookup_poly)
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 900000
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
private abbrev QB := encPair Q Es
private abbrev Out := encOption (encOption Ns)
private abbrev BoardEnc := encPair Y Js
private abbrev Boards := encList BoardEnc
private abbrev T := encPair N BoardEnc
private abbrev Targets := encList T
private abbrev RecordEnc := encPair J Boards
private abbrev Records := encList RecordEnc
private abbrev Context := encPair (encPair F Es) Targets
private abbrev Removal := encPair Q Js

private theorem row_no_poly : ComputableInPolyTime rowNo J N :=
  (headD (encA := L) (encL := R) (0,true)).fst'.comp (snd N (encPair R R)).fst'

attribute [local irreducible] lookup in
private theorem slice_poly :
    ComputableInPolyTime (fun p : (Edges × List Nat) × Nat => rowsIn p.1.1 p.1.2 p.2)
      (encPair (encPair Es Ns) N) Ns := by
  let ctx := fst (encPair (encPair Es Ns) N) N
  let row := snd (encPair (encPair Es Ns) N) N
  let key := lookup_poly.comp (ctx.fst'.fst'.prod row)
  exact filterWithInput (test := fun (p : (Edges × List Nat) × Nat) r => lookup p.1.1 r == p.2)
    (fst (encPair Es Ns) N).snd' (beq key ctx.snd')

attribute [local irreducible] rowsIn localJobs in
private theorem target_at_poly :
    ComputableInPolyTime (fun p : (Query × Edges) × Nat => targetAt p.1.1 p.1.2 p.2) (encPair QB N) T := by
  let data := fst QB N
  let q := data.fst'
  let g := snd QB N
  let rows := slice_poly.comp ((data.snd'.prod q.snd'.fst').prod g)
  let count := (length_list N).comp rows
  let localLive := local_jobs_poly.comp (rows.prod q.snd'.snd')
  exact g.prod (count.prod localLive)

attribute [local irreducible] groups targetAt in
private theorem cut_targets_poly :
    ComputableInPolyTime (fun p : Query × Edges => cutTargets p.1 p.2) QB Targets := by
  let gs := groups_poly.comp ((snd Q Es).prod (fst Q Es).snd'.fst')
  exact mapWithInput (f := fun (p : Query × Edges) g => targetAt p.1 p.2 g) gs target_at_poly

attribute [local irreducible] disagrees in
private theorem kept_against_poly :
    ComputableInPolyTime (fun p : (Rows × Job) × List Job => keptAgainst p.1.1 p.1.2 p.2)
      (encPair (encPair F J) Js) Js := by
  let key := encPair (encPair F J) Js
  let root := (fst key J).fst'
  let b := snd key J
  exact filterWithInput (test := fun (p : (Rows × Job) × List Job) b => !disagrees p.1.1 p.1.2 b)
    (snd (encPair F J) Js) (bool_not.comp (disagrees_poly.comp (root.prod b)))

attribute [local irreducible] keptAgainst lookup rowNo in
private theorem target_requests_poly :
    ComputableInPolyTime (fun p : ((Rows × Edges) × List Target) × Job =>
      targetRequests p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair Context J) Boards := by
  let input := encPair Context J
  let args := fst input T
  let ctx := args.fst'
  let t := snd input T
  let owner := lookup_poly.comp (ctx.fst'.snd'.prod (row_no_poly.comp args.snd'))
  let rest := filterWithInput
    (test := fun (p : ((Rows × Edges) × List Target) × Job) t => t.1 != lookup p.1.1.2 (rowNo p.2))
    (fst Context J).snd' (bne t.fst' owner)
  let tailored := kept_against_poly.comp ((ctx.fst'.fst'.prod args.snd').prod t.snd'.snd')
  exact mapWithInput (f := fun (p : ((Rows × Edges) × List Target) × Job) t =>
    (t.2.1,keptAgainst p.1.1.1 p.2 t.2.2)) rest (t.snd'.fst'.prod tailored)

attribute [local irreducible] resourceLabels cutTargets targetRequests in
theorem boundary_records_poly : ComputableInPolyTime boundaryRecords Q Records := by
  let q := id' (encIn := Q)
  let ls := resource_labels_poly
  let schedule := cut_targets_poly.comp (q.prod ls)
  let stage := ((q.fst'.prod ls).prod schedule).prod q.snd'.snd'
  let input := encPair Context Js
  let j := snd input J
  let req := target_requests_poly.comp ((fst input J).fst'.prod j)
  let collect := mapWithInput
    (f := fun (p : ((Rows × Edges) × List Target) × List Job) a =>
      (a,targetRequests p.1.1.1 p.1.1.2 p.1.2 a)) (snd Context Js) (j.prod req)
  exact collect.comp stage

theorem distinct_requests_poly : ComputableInPolyTime distinctRequests Records Boards :=
  (AutarkyProfile.dedup_poly BoardEnc).comp
    (flatMapWithInput (f := fun (_ : List BoundaryRecord) r => r.2) id' (snd Records RecordEnc).snd')

attribute [local irreducible] distinctRequests runLearned in
theorem rejected_requests_poly :
    ComputableInPolyTime (fun p : Rows × List BoundaryRecord => rejectedRequests p.1 p.2)
      (encPair F Records) Boards := by
  let input := encPair F Records
  let boards := distinct_requests_poly.comp (snd F Records)
  let table := (fst input BoardEnc).fst'
  let branch := snd input BoardEnc
  let solved := run_learned_poly.comp ((table.prod branch.fst').prod branch.snd')
  let no := beq solved (const (encOut := Out) (some none))
  exact filterWithInput (test := fun (p : Rows × List BoundaryRecord) (b : FilteredBoard) =>
    rejected (runLearned ((p.1,b.1),b.2))) boards no

private theorem reject_list_poly :
    ComputableInPolyTime (fun p : List BoundaryRecord × List FilteredBoard =>
      (p.1.filter fun r => r.2.any p.2.contains).map Prod.fst) (encPair Records Boards) Js := by
  let input := encPair Records Boards
  let recArgs := encPair input RecordEnc
  let requests := (snd input RecordEnc).snd'
  let failed := (fst recArgs BoardEnc).fst'.snd'
  let included := contains failed (snd recArgs BoardEnc)
  let reject := anyWithInput
    (test := fun (p : (List BoundaryRecord × List FilteredBoard) × BoundaryRecord) r => p.1.2.contains r)
    requests included
  exact (map (fst J Boards)).comp
    (filterWithInput (test := fun (p : List BoundaryRecord × List FilteredBoard) r => r.2.any p.2.contains)
      (fst Records Boards) reject)

attribute [local irreducible] boundaryRecords rejectedRequests in
theorem rejected_placements_poly : ComputableInPolyTime rejectedPlacements Q Js := by
  let records := boundary_records_poly
  let table := fst F (encPair Ns Js)
  let failed := rejected_requests_poly.comp (table.prod records)
  exact reject_list_poly.comp (records.prod failed)

private theorem remove_poly :
    ComputableInPolyTime (fun p : Query × List Job => removeJobs p.1 p.2) Removal Q := by
  let q := fst Q Js
  let gone := (fst Removal J).snd'
  let a := snd Removal J
  let remaining := filterWithInput (test := fun (p : Query × List Job) a => !p.2.contains a)
    q.snd'.snd' (bool_not.comp (contains gone a))
  exact q.fst'.prod (q.snd'.fst'.prod remaining)

attribute [local irreducible] runPruned removeJobs in
private theorem try_screened_poly :
    ComputableInPolyTime (fun p : Query × List Job => tryScreened p.1 p.2) Removal Out := by
  let gone := snd Q Js
  have empty : ComputableInPolyTime (fun p : Query × List Job => p.2.isEmpty) Removal B :=
    (beq gone (const (encOut := Js) [])).of_enc_eq (fun ⟨_,xs⟩ => by cases xs <;> rfl)
  let original := run_pruned_poly.comp (fst Q Js)
  let answer := run_pruned_poly.comp remove_poly
  let select := optionElimWithInput (body := fun (_ : Query × List Job) v => some v)
    answer original ((optionSome (encOption Ns)).comp (snd Removal (encOption Ns)))
  have fallback : ComputableInPolyTime (fun p : Query × List Job =>
      match runPruned (removeJobs p.1 p.2) with
      | none => runPruned p.1
      | some v => some v) Removal Out := by
    apply select.of_enc_eq
    intro p
    change Out (match runPruned (removeJobs p.1 p.2) with
      | none => runPruned p.1
      | some v => some v) =
        Out (Option.elim (runPruned (removeJobs p.1 p.2)) (runPruned p.1) some)
    cases runPruned (removeJobs p.1 p.2) <;> rfl
  exact empty.ite original fallback

attribute [local irreducible] tryScreened rejectedPlacements in
theorem run_screened_poly : ComputableInPolyTime runScreened Q Out :=
  try_screened_poly.comp (id'.prod rejected_placements_poly)

private theorem count_poly : ComputableInPolyTime (fun f : Rows => (domains f).length) F Y :=
  ((length_list N).comp inventory_poly).of_enc_eq (fun _ => by simp)

attribute [local irreducible] runScreened close catalogue in
theorem solve_interface_screened_poly : ComputableInPolyTime solveInterfaceScreened F Out := by
  let table := ChainMatching.Resources.collisionTable_poly
  let prepared := (table.prod count_poly).prod catalogue_poly
  let live := close_poly.comp prepared
  exact legal_poly.ite (run_screened_poly.comp (table.prod (inventory_poly.prod live))) (const none)

#print axioms boundary_records_poly
#print axioms distinct_requests_poly
#print axioms rejected_requests_poly
#print axioms rejected_placements_poly
#print axioms run_screened_poly
#print axioms solve_interface_screened_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface
