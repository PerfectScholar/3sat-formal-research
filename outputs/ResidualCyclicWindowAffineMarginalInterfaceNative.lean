import ResidualCyclicWindowAffineMarginalInterface

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Marginal

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open TwoTerminal (Names)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 870000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev F := encCNF
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev Z := encPair S G
private abbrev O := encOption B
private abbrev U := encUnary

private theorem marks_poly : ComputableInPolyTime Bridge.marks K F := by
  let name := id' (encIn := N)
  let left := name.prod (const (encOut := B) false)
  let right := name.prod (const (encOut := B) true)
  exact map (cons' left (cons' right (const (encOut := BatchBinary.encRow) [])))

attribute [local irreducible] Bridge.marks in
theorem ambient_poly : ComputableInPolyTime ambient S F :=
  listAppend' (snd G F) (marks_poly.comp (AffineRows.labels_poly.comp (fst G F)))

attribute [local irreducible] Joint.groups ambient in
theorem layout_poly : ComputableInPolyTime layout S (encList K) :=
  Joint.groups_poly.comp ((const (encOut := G) []).prod ambient_poly)

attribute [local irreducible] AffineRows.project outsideNames in
theorem projectTo_poly : ComputableInPolyTime (fun p : Rows × Names => projectTo p.1 p.2)
    (encPair G K) G :=
  AffineRows.project_poly.comp ((fst G K).prod outsideNames_poly)

attribute [local irreducible] layout projectTo in
theorem marginalRows_poly : ComputableInPolyTime marginalRows S G := by
  let args := (fst S K).fst'.prod (snd S K)
  exact flatMapWithInput (f := fun (s : State) g => projectTo s.1 g)
    layout_poly (projectTo_poly.comp args)

attribute [local irreducible] marginalRows ambient AffineRelativeBasis.select in
theorem package_poly : ComputableInPolyTime package S Z := by
  let computed := marginalRows_poly.prod id'
  let localRows := fst G S
  let source := snd G S
  let cross := AffineRelativeBasis.select_poly.comp (localRows.prod source.fst')
  exact (((listAppend' cross localRows).prod (ambient_poly.comp source)).prod cross).comp computed

attribute [local irreducible] Component.solvePieces Pair.tryRows in
private theorem decidePackage_poly (cap : Nat) : ComputableInPolyTime (decidePackage cap) Z O :=
  ((listIsEmpty' E).comp (snd S G)).ite ((Component.solvePieces_poly cap).comp (fst S G))
    (Pair.tryRows_poly cap)

attribute [local irreducible] decidePackage package XORSAT.solve in
theorem solveResidual_poly (cap : Nat) : ComputableInPolyTime (solveResidual cap) S O :=
  (XORSAT.computableInPolyTime_solve.comp (fst G F)).ite
    ((decidePackage_poly cap).comp package_poly) (const (some false))

attribute [local irreducible] solveResidual Orientation.reduced in
theorem branch_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => branch cap p.1.1 p.1.2 p.2)
      (encPair (encPair U B) G) O :=
  (solveResidual_poly cap).comp Orientation.reduced_poly

private theorem merge_poly : ComputableInPolyTime merge (encPair O O) O :=
  ComputableInPolyTime.of_finite _

private theorem header_poly : ComputableInPolyTime Boundary.header S U :=
  unary_div' (unary_sub' ((length_list BatchBinary.encRow).comp (snd G F)) (const 2)) (const 3)

attribute [local irreducible] recognized Boundary.header branch merge in
theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) S O := by
  let n := fst U G
  let rows := snd U G
  let scan (phase : Bool) := (branch_poly cap).comp ((n.prod (const (encOut := B) phase)).prod rows)
  let run := merge_poly.comp ((scan false).prod (scan true))
  exact recognized_poly.ite (run.comp (header_poly.prod (fst G F))) (const none)

attribute [local irreducible] attempt Pair.solveMixed in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly (attempt_poly cap) (Pair.solveMixed_poly cap)

attribute [local irreducible] solveMixed TwoEdgePaths.image in
theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  (solveMixed_poly cap).comp TwoEdgePaths.image_poly

#print axioms ambient_poly
#print axioms layout_poly
#print axioms projectTo_poly
#print axioms marginalRows_poly
#print axioms package_poly
#print axioms solveResidual_poly
#print axioms branch_poly
#print axioms attempt_poly
#print axioms solveMixed_poly
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Marginal
