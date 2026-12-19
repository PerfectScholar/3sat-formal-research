import ResidualBorrowedCoverSupportedFactorsSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch (aliases_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 650000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev DetailEnc := encPair (encPair E B) (encPair J J)
private abbrev Details := encList DetailEnc
private abbrev QueryEnc := encPair F (encPair Ns Js)
private abbrev Plans := encPair Es Ns
private abbrev Out := encOption (encOption Ns)
private abbrev Work := encPair (encPair QueryEnc Es) Ns
private abbrev Selection := encPair QueryEnc (encPair Plans Plans)

private theorem row_no_poly : ComputableInPolyTime rowNo J N :=
  (headD (encA := L) (encL := R) (0,true)).fst'.comp (snd N (encPair R R)).fst'

private theorem demand_poly :
    ComputableInPolyTime demand QueryEnc (encPair (encPair F Y) Js) := by
  let tail := snd F (encPair Ns Js)
  let count := (length_list N).comp tail.fst'
  exact ((fst F (encPair Ns Js)).prod count).prod tail.snd'

attribute [local irreducible] demand details in
theorem supported_links_poly : ComputableInPolyTime supportedLinks QueryEnc Es := by
  let items := details_poly.comp demand_poly
  let keep := filter (fst (encPair E B) (encPair J J)).snd'
  let jobs := snd (encPair E B) (encPair J J)
  let toEdge := (row_no_poly.comp jobs.fst').prod (row_no_poly.comp jobs.snd')
  exact ((map toEdge).comp keep).comp items

attribute [local irreducible] supportedLinks in
theorem supported_labels_poly : ComputableInPolyTime supportedLabels QueryEnc Es :=
  aliases_poly.comp supported_links_poly

attribute [local irreducible] groups in
private theorem plan_poly :
    ComputableInPolyTime (fun p : Query × Edges => plan p.1 p.2) (encPair QueryEnc Es) Plans := by
  let q := fst QueryEnc Es
  let ls := snd QueryEnc Es
  exact ls.prod (groups_poly.comp (ls.prod q.snd'.fst'))

attribute [local irreducible] piece combine in
private theorem pieces_poly :
    ComputableInPolyTime (fun p : (Query × Edges) × List Nat => solvePieces p.1.1 p.1.2 p.2) Work Out := by
  let item := snd Work N
  let root := fst Work N
  let step := piece_poly.comp (root.fst'.prod item)
  let results := mapWithInput (f := fun (p : (Query × Edges) × List Nat) g => piece p.1.1 p.1.2 g)
    (snd (encPair QueryEnc Es) Ns) step
  exact combine_poly.comp results

attribute [local irreducible] dispatch solvePieces in
theorem choose_plan_poly :
    ComputableInPolyTime (fun p : Query × (Plan × Plan) => choosePlan p.1 p.2) Selection Out := by
  let q := fst QueryEnc (encPair Plans Plans)
  let old := (snd QueryEnc (encPair Plans Plans)).fst'
  let more := (snd QueryEnc (encPair Plans Plans)).snd'
  let countOld := (length_list N).comp old.snd'
  let countNew := (length_list N).comp more.snd'
  let refined := unary_lt' countOld countNew
  let base := dispatch_poly.comp ((q.prod old.fst').prod old.snd')
  let pieces := pieces_poly.comp ((q.prod more.fst').prod more.snd')
  let select := optionElimWithInput (body := fun (_ : Query × (Plan × Plan)) r => some r)
    pieces base ((optionSome (encOption Ns)).comp (snd Selection (encOption Ns)))
  have test : ComputableInPolyTime (fun p : Query × (Plan × Plan) =>
      match solvePieces p.1 p.2.2.1 p.2.2.2 with
      | none => dispatch p.1 p.2.1.1 p.2.1.2
      | some r => some r) Selection Out := by
    apply select.of_enc_eq
    intro p
    change Out (match solvePieces p.1 p.2.2.1 p.2.2.2 with
      | none => dispatch p.1 p.2.1.1 p.2.1.2
      | some r => some r) =
        Out (Option.elim (solvePieces p.1 p.2.2.1 p.2.2.2)
          (dispatch p.1 p.2.1.1 p.2.1.2) some)
    cases solvePieces p.1 p.2.2.1 p.2.2.2 <;> rfl
  exact refined.ite test base

attribute [local irreducible] labels supportedLabels plan choosePlan in
theorem run_supported_poly : ComputableInPolyTime runSupported QueryEnc Out := by
  let q := id' (encIn := QueryEnc)
  let base := plan_poly.comp (q.prod labels_poly)
  let more := plan_poly.comp (q.prod supported_labels_poly)
  exact choose_plan_poly.comp (q.prod (base.prod more))

private theorem count_poly : ComputableInPolyTime (fun f : Rows => (domains f).length) F Y :=
  ((length_list N).comp inventory_poly).of_enc_eq (fun _ => by simp)

attribute [local irreducible] runSupported close catalogue in
theorem solve_supported_factors_poly : ComputableInPolyTime solveSupportedFactors F Out := by
  let table := ChainMatching.Resources.collisionTable_poly
  let prepared := (table.prod count_poly).prod catalogue_poly
  let live := close_poly.comp prepared
  exact legal_poly.ite (run_supported_poly.comp (table.prod (inventory_poly.prod live))) (const none)

#print axioms supported_links_poly
#print axioms supported_labels_poly
#print axioms choose_plan_poly
#print axioms run_supported_poly
#print axioms solve_supported_factors_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported
