import ResidualCyclicWindowRelativeBinarySharedMaskSolve
import ResidualCyclicWindowRelativeBinaryConditionalPeriodNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open SeparatorRank (candidates candidates_poly)
open AffineTriangularPivots (pivots_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev K := GuardImplicationTable.encOracle
private abbrev T := encPair (encPair G Ns) F

attribute [local irreducible] ComputableInPolyTime
set_option maxRecDepth 13500
set_option maxHeartbeats 2200000

private theorem check_poly : ComputableInPolyTime
    (fun p : Oracle × Clause Nat => ProjectedPins.Shared.check p.1 p.2) (encPair K R) B := by
  let U := encPair K R
  let W := encPair U L
  let x := fst W L
  let y := snd W L
  let pair := ProjectedPins.Shared.compatible_poly.comp (((x.fst').fst').prod (x.snd'.prod y))
  let inner := allWithInput (test := fun (p : (Oracle × Clause Nat) × Literal Nat) l =>
    ProjectedPins.Shared.compatible p.1.1 p.2 l) (fst U L).snd' pair
  let outer := allWithInput (test := fun (p : Oracle × Clause Nat) l =>
    p.2.all (ProjectedPins.Shared.compatible p.1 l)) (snd K R) inner
  unfold ProjectedPins.Shared.check
  exact bool_and' (bool_not.comp (fst K R).fst') outer

attribute [local irreducible] ProjectedPins.Shared.extend in
private theorem pinAt_poly : ComputableInPolyTime
    (fun p : (Oracle × Clause Nat) × Nat => pinAt p.1.1 p.1.2 p.2) (encPair (encPair K R) N) R := by
  let q := fst (encPair K R) N
  let v := snd (encPair K R) N
  let bit (b : Bool) := v.prod (const (encOut := B) b)
  let possible (b : Bool) := ProjectedPins.Shared.extend_poly.comp ((q.fst'.prod (bit b)).prod q.snd')
  let pin (b : Bool) := cons' (bit b) (const (encOut := R) [])
  unfold pinAt
  exact (possible false).ite' ((possible true).ite' (const []) (pin false)) (pin true)

private theorem names_poly : ComputableInPolyTime
    (fun p : CNF Nat × Clause Nat => names p.1 p.2) (encPair F R) Ns := by
  let left := (CNF.computableInPolyTime_distinctVars N).comp (fst F R)
  let right := (map (fst N B)).comp (snd F R)
  unfold names
  exact (AutarkyProfile.dedup_poly N).comp (listAppend' left right)

attribute [local irreducible] names pinAt in
theorem fixed_poly : ComputableInPolyTime
    (fun p : (CNF Nat × Clause Nat) × Oracle => fixed p.2 p.1.1 p.1.2) (encPair (encPair F R) K) R := by
  let J := encPair (encPair F R) K
  let q := fst J N
  let known := pinAt_poly.comp ((q.snd'.prod q.fst'.snd').prod (snd J N))
  unfold fixed
  exact flatMapWithInput (f := fun (p : (CNF Nat × Clause Nat) × Oracle) v => pinAt p.2 p.1.2 v)
    (names_poly.comp (fst (encPair F R) K)) known

theorem mask_poly : ComputableInPolyTime mask R Ns := map (fst N B)

theorem freeFrame_poly : ComputableInPolyTime (fun p : CNF Nat × List Nat => freeFrame p.1 p.2)
    (encPair F Ns) F := by
  let C := encPair F Ns
  let context := fst (encPair C R) L
  let name := (snd (encPair C R) L).fst'
  let missing : ComputableInPolyTime
      (fun p : ((CNF Nat × List Nat) × Clause Nat) × Literal Nat => !p.1.1.2.contains p.2.1)
      (encPair (encPair C R) L) B := bool_not.comp (contains context.fst'.snd' name)
  let allFree := allWithInput (test := fun (q : (CNF Nat × List Nat) × Clause Nat) l =>
    !q.1.2.contains l.1) (snd C R) missing
  unfold freeFrame
  exact filterWithInput (test := fun q c => c.all (fun l => !q.2.contains l.1)) (fst F Ns) allFree

attribute [local irreducible] freeFrame PairFrame.directions AffineTriangularPivots.pivots
  SemanticSection.pins CNF.restrictList in
theorem shape_poly : ComputableInPolyTime
    (fun p : (CNF Nat × List Nat) × List Nat => shape p.1.1 p.1.2 p.2)
    (encPair (encPair F Ns) Ns) T := by
  let body := fst F (encPair G Ns)
  let d := (snd F (encPair G Ns)).fst'
  let p := (snd F (encPair G Ns)).snd'
  let final := (d.prod p).prod
    (CanonicalResidual.SemanticSupport.FloodClosure.restrictList_poly.comp
      (body.prod (SemanticSection.pins_poly.comp p)))
  let res := fst (encPair F Ns) G
  let direction := snd (encPair F Ns) G
  let core := res.fst'.prod (direction.prod (pivots_poly.comp (direction.prod res.snd')))
  let source := (freeFrame_poly.comp (fst (encPair F Ns) Ns)).prod (snd (encPair F Ns) Ns)
  unfold shape
  exact (final.comp (core.comp (id'.prod (SemanticSection.Periods.directions_poly.comp (fst F Ns))))).comp source

attribute [local irreducible] SemanticSection.Grounding.reduceRow in
theorem reducedRows_poly : ComputableInPolyTime
    (fun p : State × Clause Nat => reducedRows p.1 p.2) (encPair S R) G := by
  let E := PhaseJoin.AffineRows.encEqn
  let ctx := fst (encPair S R) E
  let one : ComputableInPolyTime
      (fun p : (State × Clause Nat) × AffineEquation Nat => SemanticSection.Grounding.reduceRow p.1.2 p.2)
      (encPair (encPair S R) E) E :=
    SemanticSection.Grounding.reduce_row_poly.comp (ctx.snd'.prod (snd (encPair S R) E))
  unfold reducedRows
  exact mapWithInput (f := fun p e => SemanticSection.Grounding.reduceRow p.2 e) (fst S R).fst' one

attribute [local irreducible] SemanticSection.Periods.Repair.relax SemanticSection.pins
  SemanticSection.Grounding.reduceRow in
theorem repairRows_poly : ComputableInPolyTime
    (fun p : Template × XORSAT.System => repairRows p.1 p.2) (encPair T G) G := by
  let ctx := fst T G
  let r := SemanticSection.Periods.Repair.relax_poly.comp ((snd T G).prod ctx.fst'.fst')
  let p := SemanticSection.pins_poly.comp ctx.fst'.snd'
  let packed := (r.prod ctx.snd').prod p
  change ComputableInPolyTime
    (fun p : Template × XORSAT.System =>
      reducedRows (SemanticSection.Periods.Repair.relax p.2 p.1.1.1,p.1.2) (SemanticSection.pins p.1.1.2))
    (encPair T G) G
  exact reducedRows_poly.comp packed

private theorem join_poly : ComputableInPolyTime (fun p : Option Bool × Option Bool => join p.1 p.2)
    (encPair O O) O := ComputableInPolyTime.of_finite _

private abbrev Finish := encPair F (encPair G G)

attribute [local irreducible] SemanticSection.solveSection join in
theorem finishPair_poly (cap : Nat) : ComputableInPolyTime
    (fun p : CNF Nat × (XORSAT.System × XORSAT.System) => finishPair cap p.1 p.2.1 p.2.2) Finish O := by
  let f := fst F (encPair G G)
  let r := snd F (encPair G G)
  let runLeft := (SemanticSection.solveSection_poly cap).comp (r.fst'.prod f)
  let runRight := (SemanticSection.solveSection_poly cap).comp (r.snd'.prod f)
  unfold finishPair
  simpa only [decide_eq_true_eq,Function.comp_apply] using
    ((r.fst'.decide_eq' r.snd').ite runLeft (join_poly.comp (runLeft.prod runRight)))

private abbrev Two := encPair R R
private abbrev Job := encPair S Two

attribute [local irreducible] mask shape reducedRows repairRows candidates finishPair in
theorem tryFixed_poly (cap : Nat) : ComputableInPolyTime
    (fun p : State × (Clause Nat × Clause Nat) => tryFixed cap p.1 p.2.1 p.2.2) Job O := by
  let original := fst S Two
  let ps := snd S Two
  let left := mask_poly.comp ps.fst'
  let right := mask_poly.comp ps.snd'
  let tpl := shape_poly.comp ((original.snd'.prod left).prod (candidates_poly.comp original))
  let outer := fst T (encPair G G)
  let pair := snd T (encPair G G)
  let lRows := (reducedRows_poly.comp (original.prod ps.fst'))
  let rRows := (reducedRows_poly.comp (original.prod ps.snd'))
  let compose := outer.snd'.prod
    ((repairRows_poly.comp (outer.prod pair.fst')).prod (repairRows_poly.comp (outer.prod pair.snd')))
  let run := ((finishPair_poly cap).comp compose).comp (tpl.prod (lRows.prod rRows))
  unfold tryFixed
  simpa only [decide_eq_true_eq,Function.comp_apply] using ((left.decide_eq' right).ite run (const none))

attribute [local irreducible] tryFixed fixed ProjectedPins.Shared.check in
theorem tryTwo_poly (cap : Nat) : ComputableInPolyTime
    (fun p : (State × Oracle) × (Clause Nat × Clause Nat) =>
      tryTwo cap p.1.1 p.1.2 p.2.1 p.2.2) (encPair (encPair S K) Two) O := by
  let ctx := fst (encPair S K) Two
  let ps := snd (encPair S K) Two
  let live := bool_and' (check_poly.comp (ctx.snd'.prod ps.fst')) (check_poly.comp (ctx.snd'.prod ps.snd'))
  let l := fixed_poly.comp ((ctx.fst'.snd'.prod ps.fst').prod ctx.snd')
  let r := fixed_poly.comp ((ctx.fst'.snd'.prod ps.snd').prod ctx.snd')
  unfold tryTwo
  exact live.ite' ((tryFixed_poly cap).comp (ctx.fst'.prod (l.prod r))) (const none)

attribute [local irreducible] tryTwo in
theorem tryPivot_poly (cap : Nat) : ComputableInPolyTime
    (fun p : (State × Oracle) × Nat => tryPivot cap p.1.1 p.1.2 p.2)
    (encPair (encPair S K) N) O := by
  let ctx := fst (encPair S K) N
  let pin (b : Bool) := cons' ((snd (encPair S K) N).prod (const (encOut := B) b)) (const (encOut := R) [])
  unfold tryPivot
  exact (tryTwo_poly cap).comp (ctx.prod ((pin false).prod (pin true)))

attribute [local irreducible] candidates tryPivot GuardImplicationTable.build in
theorem scan_poly (cap : Nat) : ComputableInPolyTime (scan cap) S O := by
  let run := CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks.findSome_poly
    (encA := N) (encC := encPair S K) (encO := B)
    (xs := fun q : State × Oracle => candidates q.1)
    (offer := fun q v => tryPivot cap q.1 q.2 v)
    (candidates_poly.comp (fst S K)) (tryPivot_poly cap)
  unfold scan
  exact run.comp (id'.prod (GuardImplicationTable.build_poly.comp (snd G F)))

attribute [local irreducible] scan in
theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) S O :=
  ((computableInPolyTime_all_length_le 2).comp (snd G F)).ite (scan_poly cap) (const none)

theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly (attempt_poly cap) (ConditionalPeriod.solveMixed_poly cap)

#print axioms fixed_poly
#print axioms freeFrame_poly
#print axioms shape_poly
#print axioms tryTwo_poly
#print axioms solveMixed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask
