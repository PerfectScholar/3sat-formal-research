import ResidualBorrowedCoverPairProjectionsSolver
import ResidualBorrowedCoverMatchingRegionsNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.PairProjection

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 450000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Ns := encList N
private abbrev E := encPair R R
private abbrev J := encPair N E
private abbrev Js := encList J
private abbrev M := encPair J Y
private abbrev Ms := encList M
private abbrev Pin := encPair M B
private abbrev ModeEnc := encList Pin
private abbrev Modes := encList ModeEnc
private abbrev Ph := encPair B B
private abbrev BlockEnc := encPair F (encPair Js Ms)
private abbrev Blocks := encList BlockEnc
private abbrev Data := encPair Ms Blocks
private abbrev Work := Rows × (Marks × List Block)
private abbrev WorkEnc := encPair F Data
private abbrev V := encOption (encOption Ns)

private theorem unary_poly : ComputableInPolyTime unary M Modes := by
  let mode (b : Bool) : ComputableInPolyTime (fun m => [(m,b)]) M ModeEnc :=
    cons' ((id' (encIn := M)).prod (const (encOut := B) b)) (const ([] : Mode))
  exact cons' (mode false) (cons' (mode true) (const []))

private abbrev PairMarks := encPair M M

private theorem binary_poly :
    ComputableInPolyTime (fun p : Mark × Mark => binary p.1 p.2) PairMarks Modes := by
  let first := fst PairMarks Ph
  let bit := snd PairMarks Ph
  let x := first.fst'.prod bit.fst'
  let y := first.snd'.prod bit.snd'
  let mode := cons' x (cons' y (const ([] : Mode)))
  let each := mapWithInput (f := fun (p : Mark × Mark) (b : Bool × Bool) => [(p.1,b.1),(p.2,b.2)])
    (const (encIn := PairMarks) (encOut := encList Ph) phases) mode
  let order := unary_lt' (fst M M).snd' (snd M M).snd'
  apply (order.ite each (const [])).of_enc_eq
  intro p
  by_cases h : p.1.2 < p.2.2 <;> simp [binary,h]

attribute [local irreducible] unary binary in
private theorem probes_poly : ComputableInPolyTime probes Ms Modes := by
  let forms := encPair Ms M
  have each : ComputableInPolyTime (fun p : Marks × Mark => p.1.flatMap (binary p.2)) forms Modes :=
    flatMapWithInput (f := fun (p : Marks × Mark) b => binary p.2 b) (fst Ms M)
      (binary_poly.comp ((fst forms M).snd'.prod (snd forms M)))
  let fill := listAppend' (unary_poly.comp (snd Ms M)) each
  let all := flatMapWithInput (f := fun (ms : Marks) x => unary x ++ ms.flatMap (binary x)) id' fill
  exact cons' (const ([] : Mode)) all

theorem feasible_poly :
    ComputableInPolyTime (fun p : Block × Mode => feasible p.1 p.2) (encPair BlockEnc ModeEnc) B := by
  let b := fst BlockEnc ModeEnc
  let mode := snd BlockEnc ModeEnc
  let size := (length_list R).comp b.fst'
  let allowed := restrict_jobs_poly.comp (b.snd'.fst'.prod mode)
  let count := (length_list J).comp (maximum_poly.comp allowed)
  exact beq count size

attribute [local irreducible] probes feasible denies in
theorem clauses_poly : ComputableInPolyTime clauses BlockEnc F := by
  let queries := probes_poly.comp ((snd F (encPair Js Ms)).snd')
  let failed := bool_not.comp feasible_poly
  have rejected := filterWithInput (test := fun (b : Block) mode => !feasible b mode) queries failed
  exact (map denies_poly).comp rejected

private abbrev Before := Names × (List Job × Marks)
private abbrev BeforeEnc := encPair Ns (encPair Js Ms)

attribute [local irreducible] localLeft localJobs localMarks in
private theorem one_block_poly :
    ComputableInPolyTime (fun p : Before × Names => oneBlock p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair BeforeEnc Ns) BlockEnc := by
  let input := fst BeforeEnc Ns
  let area := snd BeforeEnc Ns
  let left := local_left_poly.comp (input.fst'.prod area)
  let jobs := local_jobs_poly.comp (area.prod input.snd'.fst')
  let marks := local_marks_poly.comp (area.prod input.snd'.snd')
  exact left.prod (jobs.prod marks)

private theorem blocks_poly :
    ComputableInPolyTime (fun p : Before => blocks p.1 p.2.1 p.2.2) BeforeEnc Blocks := by
  let build := parts_poly.comp ((fst Ns (encPair Js Ms)).prod (snd Ns (encPair Js Ms)).fst')
  exact mapWithInput (f := fun (p : Before) ns => oneBlock p.1 p.2.1 p.2.2 ns) build one_block_poly

attribute [local irreducible] catalogue observed blocks in
theorem prepared_poly : ComputableInPolyTime prepared F Data := by
  let inventory := encPair Ns Js
  have input : ComputableInPolyTime (fun f : Rows => (f,List.range (domains f).length,catalogue f))
      F (encPair F inventory) := id'.prod (inventory_poly.prod catalogue_poly)
  let graph := snd F inventory
  let table := ChainMatching.Resources.collisionTable_poly.comp (fst F inventory)
  let marks := observed_poly.comp (table.prod graph.snd')
  let collect := (fst inventory Ms).fst'.prod ((fst inventory Ms).snd'.prod (snd inventory Ms))
  exact ((snd inventory Ms).prod (blocks_poly.comp collect)).comp ((graph.prod marks).comp input)

attribute [local irreducible] clauses globalClauses in
theorem reduced_poly : ComputableInPolyTime (fun p : Work => reduced p.1 p.2.1 p.2.2) WorkEnc F := by
  let fields := snd F Data
  let globals := global_clauses_poly.comp ((fst F Data).prod fields.fst')
  let locals := (flatten R).comp ((map clauses_poly).comp fields.snd')
  exact listAppend' globals locals

attribute [local irreducible] TwoSAT.assignment in
private theorem trial_poly :
    ComputableInPolyTime (fun p : Rows × Block => trial p.2 (TwoSAT.assignment p.1)) (encPair F BlockEnc) Js := by
  let ctx := encPair F BlockEnc
  let input := fst ctx M
  let m := snd ctx M
  let read := TwoSAT.computableInPolyTime_assignment.comp (input.fst'.prod (unary_to_binary.comp m.snd'))
  let emit := m.prod read
  let guard := mapWithInput (f := fun (p : Rows × Block) (m : Mark) => (m,TwoSAT.assignment p.1 m.2))
    (snd F BlockEnc).snd'.snd' emit
  exact maximum_poly.comp (restrict_jobs_poly.comp ((snd F BlockEnc).snd'.fst'.prod guard))

attribute [local irreducible] trial TwoSAT.assignment in
private theorem output_poly :
    ComputableInPolyTime (fun p : Rows × List Block => outputNames p.1 p.2) (encPair F Blocks) Ns := by
  let input := encPair F Blocks
  let offered := trial_poly.comp ((fst input BlockEnc).fst'.prod (snd input BlockEnc))
  have jobs := flatMapWithInput (f := fun (p : Rows × List Block) b => trial b (TwoSAT.assignment p.1))
    (snd F Blocks) offered
  exact (map (fst N E)).comp jobs

private abbrev EvalIn := encPair F Ns

private theorem eval_clause_poly :
    ComputableInPolyTime (fun p : (Rows × List Nat) × Clause' => p.2.eval p.1.2.contains) (encPair EvalIn R) B := by
  let input := encPair EvalIn R
  let args := fst input L
  let lit := snd input L
  let value := contains args.fst'.snd' lit.fst'
  exact anyWithInput (test := fun (p : (Rows × List Nat) × Clause') (l : Literal Nat) =>
    Literal.eval p.1.2.contains l) (snd EvalIn R) (beq value lit.snd')

private theorem eval_formula_poly :
    ComputableInPolyTime (fun p : Rows × List Nat => p.1.eval p.2.contains) EvalIn B :=
  allWithInput (test := fun (p : Rows × List Nat) r => Clause.eval p.2.contains r) (fst F Ns) eval_clause_poly

theorem validate_poly :
    ComputableInPolyTime (fun p : Rows × List Nat => validate p.1 p.2) EvalIn V := by
  let found := (optionSome (encOption Ns)).comp ((optionSome Ns).comp (snd F Ns))
  exact eval_formula_poly.ite found (const none)

private abbrev SolveData := Rows × (Rows × List Block)
private abbrev SolveEnc := encPair F (encPair F Blocks)

attribute [local irreducible] validate outputNames TwoSAT.solve in
private theorem decide_reduced_poly :
    ComputableInPolyTime (fun p : SolveData => decideReduced p.1 p.2.1 p.2.2) SolveEnc V := by
  let reduced := snd F (encPair F Blocks)
  let read := output_poly.comp reduced
  let confirm := validate_poly.comp ((fst F (encPair F Blocks)).prod read)
  exact (TwoSAT.computableInPolyTime_solve.comp reduced.fst').ite confirm (const (some none))

attribute [local irreducible] decideReduced prepared reduced in
theorem solve_projected_poly : ComputableInPolyTime solveProjected F V := by
  let input := fst F Data
  let data := snd F Data
  let table := ChainMatching.Resources.collisionTable_poly.comp input
  let g := reduced_poly.comp (table.prod data)
  let launch := input.prod (g.prod data.snd')
  exact legal_poly.ite ((decide_reduced_poly.comp launch).comp (id'.prod prepared_poly)) (const none)

#print axioms clauses_poly
#print axioms reduced_poly
#print axioms solve_projected_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.PairProjection
