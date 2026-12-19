import ResidualBorrowedCoverConflictFactorsSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch (aliases_poly lookup lookup_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 680000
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
private abbrev Req := encPair (encPair F Y) Js
private abbrev Data := encPair F Js
private abbrev QueryEnc := encPair F (encPair Ns Js)
private abbrev Out := encOption (encOption Ns)
private abbrev Outputs := encList Out
private abbrev Partition := encPair QueryEnc Es
private abbrev Work := encPair Partition Ns

private theorem row_no_poly : ComputableInPolyTime rowNo J N :=
  (headD (encA := L) (encL := R) (0,true)).fst'.comp (snd N (encPair R R)).fst'

attribute [local irreducible] blocked rowNo in
private theorem links_from_poly :
    ComputableInPolyTime (fun p : (Rows × List Job) × Job => linksFrom p.1.1 p.1.2 p.2) (encPair Data J) Es := by
  let ctx := fst (encPair Data J) J
  let a := ctx.snd'
  let b := snd (encPair Data J) J
  let pair := (ctx.fst'.fst'.prod a).prod b
  let linked := filterWithInput (test := fun (p : (Rows × List Job) × Job) b => blocked p.1.1 p.2 b)
    (fst Data J).snd' (blocked_poly.comp pair)
  exact mapWithInput (f := fun (p : (Rows × List Job) × Job) b => (rowNo p.2,rowNo b))
    linked ((row_no_poly.comp a).prod (row_no_poly.comp b))

attribute [local irreducible] linksFrom in
theorem links_poly : ComputableInPolyTime (fun p : Rows × List Job => links p.1 p.2) Data Es :=
  flatMapWithInput (f := fun (p : Rows × List Job) a => linksFrom p.1 p.2 a) (snd F Js) links_from_poly

attribute [local irreducible] links in
theorem labels_poly : ComputableInPolyTime labels QueryEnc Es := by
  let args := (fst F (encPair Ns Js)).prod (snd F (encPair Ns Js)).snd'
  exact aliases_poly.comp (links_poly.comp args)

attribute [local irreducible] lookup in
theorem groups_poly : ComputableInPolyTime (fun p : Edges × List Nat => groups p.1 p.2) (encPair Es Ns) Ns := by
  let tagged := mapWithInput (f := fun (p : Edges × List Nat) r => lookup p.1 r)
    (snd Es Ns) (lookup_poly.comp ((fst (encPair Es Ns) N).fst'.prod (snd (encPair Es Ns) N)))
  exact (AutarkyProfile.dedup_poly N).comp tagged

attribute [local irreducible] lookup in
private theorem rows_in_poly :
    ComputableInPolyTime (fun p : (Edges × List Nat) × Nat => rowsIn p.1.1 p.1.2 p.2)
      (encPair (encPair Es Ns) N) Ns := by
  let ctx := fst (encPair (encPair Es Ns) N) N
  let row := snd (encPair (encPair Es Ns) N) N
  let key := lookup_poly.comp (ctx.fst'.fst'.prod row)
  exact filterWithInput (test := fun (p : (Edges × List Nat) × Nat) r => lookup p.1.1 r == p.2)
    (fst (encPair Es Ns) N).snd' (beq key ctx.snd')

attribute [local irreducible] rowsIn runLearned in
theorem piece_poly :
    ComputableInPolyTime (fun p : (Query × Edges) × Nat => piece p.1.1 p.1.2 p.2)
      (encPair Partition N) Out := by
  let root := fst Partition N
  let q := root.fst'
  let data := root.snd'.prod q.snd'.fst'
  let guess := rows_in_poly.comp (data.prod (snd Partition N))
  let stage := q.fst'.prod (q.snd'.snd'.prod guess)
  let table := fst F (encPair Js Ns)
  let rest := snd F (encPair Js Ns)
  let count := (length_list N).comp rest.snd'
  let jobs := local_jobs_poly.comp (rest.snd'.prod rest.fst')
  exact run_learned_poly.comp (((table.prod count).prod jobs).comp stage)

private theorem rejected_poly : ComputableInPolyTime rejected Out B :=
  beq (id' (encIn := Out)) (const (some none))

private theorem witnessed_poly : ComputableInPolyTime witnessed Out B := by
  let inner := encOption Ns
  let program := optionElimWithInput (body := fun (_ : Verdict) x => x.isSome)
    (id' (encIn := Out)) (const false) (optionIsSome (snd Out inner))
  exact program.of_enc_eq (fun q => by cases q <;> rfl)

private theorem names_poly : ComputableInPolyTime namesOf Out Ns := by
  let inner := encOption Ns
  let read := optionElimWithInput (body := fun (_ : Option (List Nat)) x => x)
    (id' (encIn := inner)) (const []) (snd inner Ns)
  have getDefault : ComputableInPolyTime (fun x : Option (List Nat) => x.getD []) inner Ns :=
    read.of_enc_eq (fun x => by cases x <;> rfl)
  let all := optionElimWithInput (body := fun (_ : Verdict) (x : Option (List Nat)) => x.getD [])
    (id' (encIn := Out)) (const []) (getDefault.comp (snd Out inner))
  exact all.of_enc_eq (fun q => by cases q <;> rfl)

attribute [local irreducible] rejected witnessed namesOf in
theorem combine_poly : ComputableInPolyTime combine Outputs Out := by
  let bad := anyWithInput (test := fun (_ : List Verdict) a => rejected a) id'
    (rejected_poly.comp (snd Outputs Out))
  let good := allWithInput (test := fun (_ : List Verdict) a => witnessed a) id'
    (witnessed_poly.comp (snd Outputs Out))
  let words := flatMapWithInput (f := fun (_ : List Verdict) a => namesOf a) id'
    (names_poly.comp (snd Outputs Out))
  let response := (optionSome (encOption Ns)).comp ((optionSome Ns).comp words)
  exact bad.ite (const (some none)) (good.ite response (const none))

attribute [local irreducible] piece combine in
private theorem solve_pieces_poly :
    ComputableInPolyTime (fun p : (Query × Edges) × List Nat => solvePieces p.1.1 p.1.2 p.2) Work Out := by
  let source := fst Work N
  let task := source.fst'.prod (snd Work N)
  let outcomes := mapWithInput (f := fun (p : (Query × Edges) × List Nat) g => piece p.1.1 p.1.2 g)
    (snd Partition Ns) (piece_poly.comp task)
  exact combine_poly.comp outcomes

attribute [local irreducible] runLearned in
private theorem whole_poly : ComputableInPolyTime whole QueryEnc Out := by
  let args := snd F (encPair Ns Js)
  let count := (length_list N).comp args.fst'
  let source := (fst F (encPair Ns Js)).prod count
  exact run_learned_poly.comp (source.prod args.snd')

attribute [local irreducible] solvePieces whole in
theorem dispatch_poly :
    ComputableInPolyTime (fun p : (Query × Edges) × List Nat => dispatch p.1.1 p.1.2 p.2) Work Out := by
  let backup := whole_poly.comp (fst Partition Ns).fst'
  let active := unary_lt' (const 1) ((length_list N).comp (snd Partition Ns))
  let selected := optionElimWithInput (body := fun (_ : (Query × Edges) × List Nat) r => some r)
    solve_pieces_poly backup ((optionSome (encOption Ns)).comp (snd Work (encOption Ns)))
  have ready : ComputableInPolyTime (fun p : (Query × Edges) × List Nat =>
      match solvePieces p.1.1 p.1.2 p.2 with | none => whole p.1.1 | some r => some r) Work Out := by
    exact selected.of_enc_eq (fun p => by cases solvePieces p.1.1 p.1.2 p.2 <;> rfl)
  exact active.ite ready backup

attribute [local irreducible] labels groups dispatch in
theorem run_factored_poly : ComputableInPolyTime runFactored QueryEnc Out := by
  let staged := (id' (encIn := QueryEnc)).prod labels_poly
  let q := fst QueryEnc Es
  let part := snd QueryEnc Es
  let gs := groups_poly.comp (part.prod q.snd'.fst')
  exact dispatch_poly.comp (((id' (encIn := Partition)).prod gs).comp staged)

private theorem count_poly :
    ComputableInPolyTime (fun f : Rows => (domains f).length) F Y :=
  ((length_list N).comp inventory_poly).of_enc_eq (fun _ => by simp)

attribute [local irreducible] runFactored close catalogue in
theorem solve_factored_poly : ComputableInPolyTime solveFactored F Out := by
  let args := ChainMatching.Resources.collisionTable_poly.prod count_poly
  let ready := args.prod catalogue_poly
  let table := ChainMatching.Resources.collisionTable_poly
  let live := close_poly.comp ready
  exact legal_poly.ite (run_factored_poly.comp (table.prod (inventory_poly.prod live))) (const none)

#print axioms links_poly
#print axioms labels_poly
#print axioms groups_poly
#print axioms piece_poly
#print axioms combine_poly
#print axioms run_factored_poly
#print axioms solve_factored_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors
