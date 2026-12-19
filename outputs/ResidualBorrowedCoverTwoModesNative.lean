import ResidualBorrowedCoverTwoModesSolver
import ResidualBorrowedCoverTwoModesEnumerationNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch (lookup lookup_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 980000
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
private abbrev Out := encOption (encOption Ns)
private abbrev P := encPair B B
private abbrev PairArgs := encPair (encPair F E) E
private abbrev FC := encPair F Plan

attribute [local irreducible] lookup in
private theorem slice_poly :
    ComputableInPolyTime (fun p : (Edges × List Nat) × Nat => rowsIn p.1.1 p.1.2 p.2)
      (encPair (encPair Es Ns) N) Ns := by
  let ctx := fst (encPair (encPair Es Ns) N) N
  let row := snd (encPair (encPair Es Ns) N) N
  let key := lookup_poly.comp (ctx.fst'.fst'.prod row)
  exact filterWithInput (test := fun (p : (Edges × List Nat) × Nat) r => lookup p.1.1 r == p.2)
    (fst (encPair Es Ns) N).snd' (beq key ctx.snd')

attribute [local irreducible] rowsIn localJobs classifyModes in
private theorem mode_entry_poly :
    ComputableInPolyTime (fun p : (Query × Edges) × Nat => modeEntry p.1.1 p.1.2 p.2)
      (encPair (encPair Q Es) N) E := by
  let ctx := fst (encPair Q Es) N
  let q := ctx.fst'
  let g := snd (encPair Q Es) N
  let rows := slice_poly.comp ((ctx.snd'.prod q.snd'.fst').prod g)
  let size := (length_list N).comp rows
  let live := local_jobs_poly.comp (rows.prod q.snd'.snd')
  exact g.prod (classify_modes_poly.comp (size.prod live))

attribute [local irreducible] resourceLabels groups modeEntry in
theorem mode_plan_poly : ComputableInPolyTime modePlan Q Plan := by
  let keys := groups_poly.comp ((snd Q Es).prod (fst Q Es).snd'.fst')
  let out := mapWithInput (f := fun (p : Query × Edges) g => modeEntry p.1 p.2 g) keys mode_entry_poly
  exact out.comp (id'.prod resource_labels_poly)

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

attribute [local irreducible] readOption in
private theorem units_poly : ComputableInPolyTime modeUnits E F := by
  let e := fst E B
  let bit := snd E B
  let reply := read_option_poly
  have unavailable : ComputableInPolyTime (fun p : Entry × Bool => (readOption p.1 p.2).isNone)
      (encPair E B) B := by
    apply (bool_not.comp (optionIsSome reply)).of_enc_eq
    intro p
    change B (readOption p.1 p.2).isNone = B (!(readOption p.1 p.2).isSome)
    cases readOption p.1 p.2 <;> rfl
  let bits := filterWithInput (test := fun (e : Entry) b => (readOption e b).isNone)
    (const [false,true]) unavailable
  let literal := e.fst'.prod (bool_not.comp bit)
  exact mapWithInput (f := fun (e : Entry) b => unitDeny e.1 b) bits (cons' literal (const []))

attribute [local irreducible] disagrees in
private theorem incompatible_poly :
    ComputableInPolyTime (fun p : Rows × (List Job × List Job) => incompatible p.1 p.2.1 p.2.2)
      (encPair F (encPair Js Js)) B := by
  let root := encPair F (encPair Js Js)
  let left := encPair root J
  let args := fst left J
  let y := snd left J
  let test := disagrees_poly.comp ((args.fst'.fst'.prod args.snd').prod y)
  let inner := anyWithInput (test := fun (p : (Rows × (List Job × List Job)) × Job) b =>
    disagrees p.1.1 p.2 b) (fst root J).snd'.snd' test
  exact anyWithInput (test := fun (p : Rows × (List Job × List Job)) a =>
    p.2.2.any (disagrees p.1 a)) (snd F (encPair Js Js)).fst' inner

attribute [local irreducible] readOption incompatible in
private theorem pairs_poly :
    ComputableInPolyTime (fun p : (Rows × Entry) × Entry => modePairs p.1.1 p.1.2 p.2) PairArgs F := by
  let input := fst PairArgs P
  let phase := snd PairArgs P
  let e := input.fst'.snd'
  let f := input.snd'
  let left := optionGetDWithInput (read_option_poly.comp (e.prod phase.fst')) (const [])
  let right := optionGetDWithInput (read_option_poly.comp (f.prod phase.snd')) (const [])
  let bad := incompatible_poly.comp (input.fst'.fst'.prod (left.prod right))
  let selected := filterWithInput (test := fun (p : (Rows × Entry) × Entry) (v : Bool × Bool) =>
    incompatible p.1.1 ((readOption p.1.2 v.1).getD []) ((readOption p.2 v.2).getD []))
    (const phases) bad
  let a := e.fst'.prod (bool_not.comp phase.fst')
  let b := f.fst'.prod (bool_not.comp phase.snd')
  exact mapWithInput (f := fun (p : (Rows × Entry) × Entry) (v : Bool × Bool) => pairDeny p.1.2.1 p.2.1 v.1 v.2)
    selected (cons' a (cons' b (const [])))

attribute [local irreducible] modeUnits modePairs in
theorem compile_modes_poly :
    ComputableInPolyTime (fun p : Rows × List Entry => compileModes p.1 p.2) FC F := by
  let unary := flatMapWithInput (f := fun (_ : Rows × List Entry) e => modeUnits e)
    (snd F Plan) (units_poly.comp (snd FC E))
  let row := encPair FC E
  let root := fst row E
  let args := ((root.fst'.fst'.prod root.snd').prod (snd row E))
  let line := flatMapWithInput (f := fun (p : (Rows × List Entry) × Entry) f => modePairs p.1.1 p.2 f)
    (fst FC E).snd' (pairs_poly.comp args)
  let binary := flatMapWithInput (f := fun (p : Rows × List Entry) e => p.2.flatMap (modePairs p.1 e))
    (snd F Plan) line
  exact listAppend' unary binary

private theorem enabled_poly : ComputableInPolyTime enabled Plan B := by
  unfold enabled
  exact allWithInput (test := fun (_ : List Entry) (e : Entry) => e.2.isSome)
    (id' (encIn := Plan)) (optionIsSome (snd Plan E).snd')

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

attribute [local irreducible] compileModes assembled enabled TwoSAT.solve TwoSAT.assignment in
theorem decide_modes_poly :
    ComputableInPolyTime (fun p : Rows × List Entry => decideModes p.1 p.2) FC Out := by
  let prep := compile_modes_poly.prod (snd F Plan)
  let solved := TwoSAT.computableInPolyTime_solve.comp (fst F Plan)
  let witness := (optionSome (encOption Ns)).comp ((optionSome Ns).comp recover_values_poly)
  let answer := solved.ite witness (const (some none))
  exact (enabled_poly.comp (snd F Plan)).ite (answer.comp prep) (const none)

attribute [local irreducible] decideModes modePlan in
theorem run_modes_poly : ComputableInPolyTime runModes Q Out :=
  decide_modes_poly.comp ((fst F (encPair Ns Js)).prod mode_plan_poly)

attribute [local irreducible] runModes runScreened in
theorem run_with_modes_poly : ComputableInPolyTime runWithModes Q Out := by
  let choose := optionElimWithInput (body := fun (_ : Query) v => some v)
    run_modes_poly run_screened_poly ((optionSome (encOption Ns)).comp (snd Q (encOption Ns)))
  apply choose.of_enc_eq
  intro q
  unfold runWithModes
  cases runModes q <;> rfl

private theorem count_poly : ComputableInPolyTime (fun f : Rows => (domains f).length) F Y :=
  ((length_list N).comp inventory_poly).of_enc_eq (fun _ => by simp)

attribute [local irreducible] runWithModes close catalogue in
theorem solve_two_modes_poly : ComputableInPolyTime solveTwoModes F Out := by
  let table := ChainMatching.Resources.collisionTable_poly
  let prepared := (table.prod count_poly).prod catalogue_poly
  let live := close_poly.comp prepared
  exact legal_poly.ite (run_with_modes_poly.comp (table.prod (inventory_poly.prod live))) (const none)

#print axioms mode_plan_poly
#print axioms compile_modes_poly
#print axioms decide_modes_poly
#print axioms run_modes_poly
#print axioms run_with_modes_poly
#print axioms solve_two_modes_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes
