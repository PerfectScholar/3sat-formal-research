import ResidualBorrowedCoverRekeyedComponentsSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch (lookup_poly aliases_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 560000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J
private abbrev I := encPair J N
private abbrev Is := encList I
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev Pairing := encPair F Is
private abbrev Input := (Rows × Nat) × List Job
private abbrev EncIn := encPair (encPair F Y) Js
private abbrev Exec := encPair (encPair F Y) Is
private abbrev Out := encOption (encOption Ns)

theorem blocked_poly :
    ComputableInPolyTime (fun p : (Rows × Job) × Job => blocked p.1.1 p.1.2 p.2)
      (encPair (encPair F J) J) B := by
  let a := (fst (encPair F J) J).snd'
  let b := snd (encPair F J) J
  let cross := bne a.snd'.fst' b.snd'.fst'
  let shared := beq a.snd'.snd' b.snd'.snd'
  exact bool_or' (bool_and' cross shared) disagrees_poly

private theorem edges_from_poly :
    ComputableInPolyTime (fun p : (Rows × List Indexed) × Indexed => edgesFrom p.1.1 p.1.2 p.2)
      (encPair Pairing I) Es := by
  let ctx := fst (encPair Pairing I) I
  let a := ctx.snd'
  let b := snd (encPair Pairing I) I
  let args := (ctx.fst'.fst'.prod a.fst').prod b.fst'
  let hits := filterWithInput (test := fun (p : (Rows × List Indexed) × Indexed) (c : Indexed) =>
    blocked p.1.1 p.2.1 c.1) (fst Pairing I).snd' (blocked_poly.comp args)
  exact mapWithInput (f := fun (p : (Rows × List Indexed) × Indexed) (c : Indexed) => (p.2.2,c.2))
    hits (a.snd'.prod b.snd')

theorem edges_poly :
    ComputableInPolyTime (fun p : Rows × List Indexed => edges p.1 p.2) Pairing Es :=
  flatMapWithInput (f := fun (p : Rows × List Indexed) a => edgesFrom p.1 p.2 a)
    (snd F Is) edges_from_poly

private theorem label_poly :
    ComputableInPolyTime (fun p : Edges × List Indexed => label p.1 p.2) (encPair Es Is) Is := by
  let root := fst (encPair Es Is) I
  let item := snd (encPair Es Is) I
  let color := lookup_poly.comp (root.fst'.prod item.snd')
  exact mapWithInput (f := fun (p : Edges × List Indexed) (a : Indexed) =>
    (a.1,CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch.lookup p.1 a.2))
    (snd Es Is) (item.fst'.prod color)

attribute [local irreducible] edges label in
theorem prepare_poly :
    ComputableInPolyTime (fun p : Rows × List Indexed => prepare p.1 p.2) Pairing Is :=
  label_poly.comp ((aliases_poly.comp edges_poly).prod (snd F Is))

attribute [local irreducible] prepare in
theorem annotate_poly :
    ComputableInPolyTime (fun p : Rows × List Job => annotate p.1 p.2) (encPair F Js) Is := by
  let binary := (fst J Y).prod (unary_to_binary.comp (snd J Y))
  let indexed := (map binary).comp (zipIdx J)
  apply (prepare_poly.comp ((fst F Js).prod (indexed.comp (snd F Js)))).of_enc_eq
  intro p
  simp [annotate,List.map_id_fun']

attribute [local irreducible] blocked in
private theorem pair_check_poly :
    ComputableInPolyTime (fun p : (Rows × Marked) × Marked => pairCheck p.1.1 p.1.2 p.2)
      (encPair (encPair F I) I) B := by
  let q := fst (encPair F I) I
  let a := q.snd'
  let b := snd (encPair F I) I
  let arguments := (q.fst'.prod a.fst').prod b.fst'
  let sameRow := beq a.fst'.snd'.fst' b.fst'.snd'.fst'
  exact bool_or' sameRow (beq (beq a.snd' b.snd') (blocked_poly.comp arguments))

attribute [local irreducible] pairCheck in
theorem check_poly :
    ComputableInPolyTime (fun p : Rows × List Marked => check p.1 p.2) Pairing B := by
  let root := fst (encPair Pairing I) I
  let b := snd (encPair Pairing I) I
  let args := (root.fst'.fst'.prod root.snd').prod b
  let every := allWithInput (test := fun (p : (Rows × List Marked) × Marked) d => pairCheck p.1.1 p.2 d)
    (fst Pairing I).snd' (pair_check_poly.comp args)
  exact allWithInput (test := fun (p : Rows × List Marked) a => p.2.all (pairCheck p.1 a))
    (snd F Is) every

private theorem rekey_poly : ComputableInPolyTime rekey I J := by
  let a := fst J N
  let c := snd J N
  let key := cons' (c.prod (const (encOut := B) true)) (const (encOut := R) [])
  exact a.fst'.prod (a.snd'.fst'.prod key)

attribute [local irreducible] check maximum rekey in
theorem execute_poly :
    ComputableInPolyTime (fun p : (Rows × Nat) × List Marked => execute p.1.1 p.1.2 p.2) Exec Out := by
  let state := fst (encPair F Y) Is
  let opts := snd (encPair F Y) Is
  let table := state.fst'
  let gate := check_poly.comp (table.prod opts)
  let picked := maximum_poly.comp ((map rekey_poly).comp opts)
  let saved := state.snd'.prod picked
  let matched := snd Y Js
  let names := (map (fst N (encPair R R))).comp matched
  let yes := (optionSome (encOption Ns)).comp ((optionSome Ns).comp names)
  let decideCount := beq ((length_list J).comp matched) (fst Y Js)
  exact gate.ite ((decideCount.ite yes (const (some none))).comp saved) (const none)

attribute [local irreducible] execute annotate in
theorem run_board_poly :
    ComputableInPolyTime (fun p : Input => runBoard p.1.1 p.1.2 p.2) EncIn Out := by
  let state := fst (encPair F Y) Js
  let live := snd (encPair F Y) Js
  exact execute_poly.comp (state.prod (annotate_poly.comp (state.fst'.prod live)))

private theorem count_poly :
    ComputableInPolyTime (fun f : Rows => (domains f).length) F Y :=
  ((length_list N).comp inventory_poly).of_enc_eq (fun _ => by simp)

attribute [local irreducible] runBoard close catalogue in
theorem formula_poly : ComputableInPolyTime solveRekey F Out := by
  let state := ChainMatching.Resources.collisionTable_poly.prod count_poly
  let params := fst (encPair F Y) Js
  let setup := state.prod catalogue_poly
  let ready := params.prod close_poly
  exact legal_poly.ite ((run_board_poly.comp ready).comp setup) (const none)

#print axioms edges_poly
#print axioms annotate_poly
#print axioms check_poly
#print axioms run_board_poly
#print axioms formula_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey
