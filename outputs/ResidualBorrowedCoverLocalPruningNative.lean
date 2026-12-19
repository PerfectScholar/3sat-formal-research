import ResidualBorrowedCoverLocalPruning

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch (lookup lookup_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 680000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J
private abbrev Es := encList (encPair N N)
private abbrev Ns := encList N
private abbrev Q := encPair F (encPair Ns Js)
private abbrev Req := encPair (encPair F Y) Js
private abbrev Out := encOption (encOption Ns)
private abbrev Partition := encPair Q Es
private abbrev PieceArgs := encPair Partition N
private abbrev Removal := encPair Q Js

attribute [local irreducible] labels in
theorem resource_labels_poly : ComputableInPolyTime resourceLabels Q Es :=
  labels_poly.comp ((const (encOut := F) []).prod (snd F (encPair Ns Js)))

attribute [local irreducible] lookup in
private theorem bucket_rows_poly :
    ComputableInPolyTime (fun p : (Edges × List Nat) × Nat => rowsIn p.1.1 p.1.2 p.2)
      (encPair (encPair Es Ns) N) Ns := by
  let ctx := fst (encPair (encPair Es Ns) N) N
  let row := snd (encPair (encPair Es Ns) N) N
  let key := lookup_poly.comp (ctx.fst'.fst'.prod row)
  exact filterWithInput (test := fun (p : (Edges × List Nat) × Nat) r => lookup p.1.1 r == p.2)
    (fst (encPair Es Ns) N).snd' (beq key ctx.snd')

attribute [local irreducible] refutes in
private theorem filter_refuted_poly :
    ComputableInPolyTime (fun q : Request => q.2.filter fun a => refutes q.1.1 q.1.2 q.2 a a) Req Js := by
  let args := fst Req J
  let a := snd Req J
  exact filterWithInput (test := fun (q : Request) a => refutes q.1.1 q.1.2 q.2 a a)
    (snd (encPair F Y) Js) (refutes_poly.comp (args.prod (a.prod a)))

attribute [local irreducible] rowsIn localJobs refutes in
private theorem refuted_in_poly :
    ComputableInPolyTime (fun p : (Query × Edges) × Nat => refutedIn p.1.1 p.1.2 p.2) PieceArgs Js := by
  let input := fst Partition N
  let q := input.fst'
  let rows := bucket_rows_poly.comp ((input.snd'.prod q.snd'.fst').prod (snd Partition N))
  let count := (length_list N).comp rows
  let localLive := local_jobs_poly.comp (rows.prod q.snd'.snd')
  exact filter_refuted_poly.comp ((q.fst'.prod count).prod localLive)

attribute [local irreducible] resourceLabels groups refutedIn in
theorem refuted_jobs_poly : ComputableInPolyTime refutedJobs Q Js := by
  let byGroup := groups_poly.comp ((snd Q Es).prod (fst Q Es).snd'.fst')
  let classify := flatMapWithInput (f := fun (p : Query × Edges) g => refutedIn p.1 p.2 g)
    byGroup refuted_in_poly
  exact classify.comp (id'.prod resource_labels_poly)

private theorem remove_jobs_poly :
    ComputableInPolyTime (fun p : Query × List Job => removeJobs p.1 p.2) Removal Q := by
  let q := fst Q Js
  let gone := (fst Removal J).snd'
  let a := snd Removal J
  let remaining := filterWithInput (test := fun (p : Query × List Job) a => !p.2.contains a)
    q.snd'.snd' (bool_not.comp (contains gone a))
  exact q.fst'.prod (q.snd'.fst'.prod remaining)

attribute [local irreducible] refutedJobs removeJobs in
theorem pruned_poly : ComputableInPolyTime pruned Q Q :=
  remove_jobs_poly.comp (id'.prod refuted_jobs_poly)

attribute [local irreducible] runSupported removeJobs in
private theorem try_pruned_poly :
    ComputableInPolyTime (fun p : Query × List Job => tryPruned p.1 p.2) Removal Out := by
  let gone := snd Q Js
  have empty : ComputableInPolyTime (fun p : Query × List Job => p.2.isEmpty) Removal B :=
    (beq gone (const (encOut := Js) [])).of_enc_eq (fun ⟨_,xs⟩ => by cases xs <;> rfl)
  let original := run_supported_poly.comp (fst Q Js)
  let answer := run_supported_poly.comp remove_jobs_poly
  let select := optionElimWithInput (body := fun (_ : Query × List Job) v => some v)
    answer original ((optionSome (encOption Ns)).comp (snd Removal (encOption Ns)))
  have fallback : ComputableInPolyTime (fun p : Query × List Job =>
      match runSupported (removeJobs p.1 p.2) with
      | none => runSupported p.1
      | some v => some v) Removal Out := by
    apply select.of_enc_eq
    intro p
    change Out (match runSupported (removeJobs p.1 p.2) with
      | none => runSupported p.1
      | some v => some v) =
        Out (Option.elim (runSupported (removeJobs p.1 p.2)) (runSupported p.1) some)
    cases runSupported (removeJobs p.1 p.2) <;> rfl
  exact empty.ite original fallback

attribute [local irreducible] tryPruned refutedJobs in
theorem run_pruned_poly : ComputableInPolyTime runPruned Q Out :=
  try_pruned_poly.comp (id'.prod refuted_jobs_poly)

private theorem count_poly : ComputableInPolyTime (fun f : Rows => (domains f).length) F Y :=
  ((length_list N).comp inventory_poly).of_enc_eq (fun _ => by simp)

attribute [local irreducible] runPruned close catalogue in
theorem solve_local_pruning_poly : ComputableInPolyTime solveLocalPruning F Out := by
  let table := ChainMatching.Resources.collisionTable_poly
  let prepared := (table.prod count_poly).prod catalogue_poly
  let live := close_poly.comp prepared
  exact legal_poly.ite (run_pruned_poly.comp (table.prod (inventory_poly.prod live))) (const none)

#print axioms resource_labels_poly
#print axioms refuted_jobs_poly
#print axioms pruned_poly
#print axioms run_pruned_poly
#print axioms solve_local_pruning_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning
