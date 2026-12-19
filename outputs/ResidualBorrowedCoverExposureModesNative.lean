import ResidualBorrowedCoverExposureModesSolver
import ResidualBorrowedCoverExposureModesProfileNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch (lookup lookup_poly)
open scoped List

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
private abbrev PX := encPair (encPair F (encPair Y Js)) Ns
private abbrev Context := encPair Q Es
private abbrev Part := encPair Context N
private abbrev Values := encOption Ns
private abbrev Out := encOption Values
private abbrev Work := encPair Q Q

private theorem row_no_poly : ComputableInPolyTime rowNo J N :=
  (headD (encA := L) (encL := R) (0,true)).fst'.comp (snd N (encPair R R)).fst'

attribute [local irreducible] lookup rowNo in
private theorem outside_names_poly :
    ComputableInPolyTime (fun p : (Query × Edges) × Nat => outsideNames p.1.1 p.1.2 p.2) Part Ns := by
  let root := fst Part J
  let q := root.fst'.fst'
  let labels := root.fst'.snd'
  let target := root.snd'
  let j := snd Part J
  let id := lookup_poly.comp (labels.prod (row_no_poly.comp j))
  let live := (fst Context N).fst'.snd'.snd'
  let filtered := filterWithInput (test := fun (p : (Query × Edges) × Nat) (j : Job) =>
    lookup p.1.2 (rowNo j) != p.2) live (bne id target)
  exact (AutarkyProfile.dedup_poly N).comp ((map (fst N (encPair R R))).comp filtered)

attribute [local irreducible] lookup in
private theorem slice_poly :
    ComputableInPolyTime (fun p : (Edges × List Nat) × Nat => rowsIn p.1.1 p.1.2 p.2)
      (encPair (encPair Es Ns) N) Ns := by
  let ctx := fst (encPair (encPair Es Ns) N) N
  let row := snd (encPair (encPair Es Ns) N) N
  let key := lookup_poly.comp (ctx.fst'.fst'.prod row)
  exact filterWithInput (test := fun (p : (Edges × List Nat) × Nat) r => lookup p.1.1 r == p.2)
    (fst (encPair Es Ns) N).snd' (beq key ctx.snd')

attribute [local irreducible] rowsIn localJobs outsideNames in
theorem block_profile_poly :
    ComputableInPolyTime (fun p : (Query × Edges) × Nat => blockProfile p.1.1 p.1.2 p.2) Part PX := by
  let root := fst Context N
  let q := root.fst'
  let label := root.snd'
  let g := snd Context N
  let rows := slice_poly.comp ((label.prod q.snd'.fst').prod g)
  let count := (length_list N).comp rows
  let localLive := local_jobs_poly.comp (rows.prod q.snd'.snd')
  exact (q.fst'.prod (count.prod localLive)).prod outside_names_poly

attribute [local irreducible] safeProfileModes in
private theorem block_options_poly : ComputableInPolyTime blockOptions PX Js := by
  let m := snd PX M
  let left := optionGetDWithInput m.fst' (const [])
  let right := optionGetDWithInput m.snd' (const [])
  let branch := optionElimWithInput (body := fun (_ : Profile) m => m.1.getD [] ++ m.2.getD [])
    safe_profile_modes_poly (fst (encPair F (encPair Y Js)) Ns).snd'.snd' (listAppend' left right)
  apply branch.of_enc_eq
  intro p
  change Js (match safeProfileModes p with
    | none => p.1.2.2
    | some m => m.1.getD [] ++ m.2.getD []) =
      Js (Option.elim (safeProfileModes p) p.1.2.2 fun m => m.1.getD [] ++ m.2.getD [])
  cases safeProfileModes p <;> rfl

attribute [local irreducible] groups resourceLabels blockOptions blockProfile in
theorem selected_options_poly : ComputableInPolyTime selectedOptions Q Js := by
  let buckets := groups_poly.comp ((snd Q Es).prod (fst Q Es).snd'.fst')
  let gather := flatMapWithInput (f := fun (p : Query × Edges) g => componentOptions p.1 p.2 g)
    buckets (block_options_poly.comp block_profile_poly)
  exact gather.comp (id'.prod resource_labels_poly)

attribute [local irreducible] selectedOptions in
theorem compress_poly : ComputableInPolyTime compress Q Q := by
  let table := fst F (encPair Ns Js)
  let rows := (snd F (encPair Ns Js)).fst'
  let live := (snd F (encPair Ns Js)).snd'
  let chosen := selected_options_poly.comp (fst Q J)
  let job := snd Q J
  let newLive := filterWithInput (test := fun (q : Query) (j : Job) => (selectedOptions q).contains j)
    live (contains chosen job)
  exact table.prod (rows.prod newLive)

attribute [local irreducible] runClosed in
private theorem try_compressed_poly :
    ComputableInPolyTime (fun p : Query × Query => tryCompressed p.1 p.2) Work Out := by
  let original := fst Q Q
  let reduced := snd Q Q
  let countOld := (length_list J).comp original.snd'.snd'
  let countNew := (length_list J).comp reduced.snd'.snd'
  let progressed := unary_lt' countNew countOld
  let old := run_closed_poly.comp original
  let step := run_closed_poly.comp reduced
  let ifNew := optionElimWithInput (body := fun (_ : Query × Query) v => some v)
    step old ((optionSome Values).comp (snd Work Values))
  have choose : ComputableInPolyTime (fun p : Query × Query =>
      match runClosed p.2 with
      | none => runClosed p.1
      | some v => some v) Work Out := by
    apply ifNew.of_enc_eq
    intro p
    change Out (match runClosed p.2 with
      | none => runClosed p.1
      | some v => some v) = Out (Option.elim (runClosed p.2) (runClosed p.1) some)
    cases runClosed p.2 <;> rfl
  exact progressed.ite choose old

attribute [local irreducible] tryCompressed compress in
theorem run_exposure_poly : ComputableInPolyTime runExposure Q Out :=
  try_compressed_poly.comp (id'.prod compress_poly)

private theorem count_poly : ComputableInPolyTime (fun f : Rows => (domains f).length) F Y :=
  ((length_list N).comp inventory_poly).of_enc_eq (fun _ => by simp)

attribute [local irreducible] runExposure close catalogue in
theorem solve_exposure_poly : ComputableInPolyTime solveExposure F Out := by
  let table := ChainMatching.Resources.collisionTable_poly
  let prepared := (table.prod count_poly).prod catalogue_poly
  let live := close_poly.comp prepared
  exact legal_poly.ite (run_exposure_poly.comp (table.prod (inventory_poly.prod live))) (const none)

#print axioms block_profile_poly
#print axioms selected_options_poly
#print axioms compress_poly
#print axioms run_exposure_poly
#print axioms solve_exposure_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure
