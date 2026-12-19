import ResidualCyclicWindowAffineZeroSeamsSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Seam

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open TwoTerminal (Names)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 760000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev B := encBool
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev O := encOption B
private abbrev Ps := encList S

attribute [local irreducible] Joint.normalized Marginal.ambient in
theorem normalized_poly : ComputableInPolyTime normalized S S :=
  Joint.normalized_poly.comp ((fst G F).prod Marginal.ambient_poly)

attribute [local irreducible] normalized Joint.split in
theorem packets_poly : ComputableInPolyTime packets S Ps :=
  Joint.split_poly.comp normalized_poly

attribute [local irreducible] Overlay.solveResidual GuardFactor.collect in
theorem splitSolve_poly (cap : Nat) : ComputableInPolyTime (splitSolve cap) Ps O :=
  GuardFactor.collect_poly.comp (map (Overlay.solveResidual_poly cap))

attribute [local irreducible] packets Overlay.solveResidual splitSolve in
theorem solveResidual_poly (cap : Nat) : ComputableInPolyTime (solveResidual cap) S O := by
  let arg := packets_poly.prod id'
  let ps := fst Ps S
  let count := (length_list S).comp ps
  let few := unary_le' count (const (encOut := U) 2)
  let prior := (Overlay.solveResidual_poly cap).comp (snd Ps S)
  let split := (splitSolve_poly cap).comp ps
  exact (few.ite prior split).comp arg |>.of_enc_eq
    (fun _ => by simp only [solveResidual,Function.comp_apply,decide_eq_true_eq])

attribute [local irreducible] solveResidual Orientation.reduced in
private theorem branch_poly (cap : Nat) :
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
  let execute := merge_poly.comp ((scan false).prod (scan true))
  exact recognized_poly.ite (execute.comp (header_poly.prod (fst G F))) (const none)

attribute [local irreducible] attempt Overlay.solveMixed in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly (attempt_poly cap) (Overlay.solveMixed_poly cap)

attribute [local irreducible] solveMixed TwoEdgePaths.image in
theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  (solveMixed_poly cap).comp TwoEdgePaths.image_poly

#print axioms normalized_poly
#print axioms packets_poly
#print axioms splitSolve_poly
#print axioms solveResidual_poly
#print axioms attempt_poly
#print axioms solveMixed_poly
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Seam
