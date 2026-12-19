import ResidualCyclicWindowAffineHigherOverlaySolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Overlay

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open TwoTerminal (Names)

set_option maxHeartbeats 1200000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev Ks := encList K
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev O := encOption B
private abbrev A := encPair K G
private abbrev As := encList A
private abbrev P := encPair (encPair K K) G
private abbrev Ps := encList P
private abbrev D := encPair S (encOption Ks)

attribute [local irreducible] PathOrder.charts PathOrder.links PathOrder.reconstruction
    PathOrder.order AffineRelativeBasis.select in
theorem prepare_poly : ComputableInPolyTime prepare S D := by
  let initial := PathOrder.charts_poly.prod id'
  let cs := fst As S
  let es := (snd As S).fst'
  let relations := (PathOrder.links_poly.comp (es.prod cs)).prod id'
  let ls := fst Ps (encPair As S)
  let rest := snd Ps (encPair As S)
  let board := PathOrder.reconstruction_poly.comp (rest.fst'.prod ls)
  let required := (board.prod rest.snd')
  let h := fst G S
  let q := snd G S
  let extra := AffineRelativeBasis.select_poly.comp (h.prod q.fst')
  let aug := ((listAppend' h extra).prod q.snd').comp required
  let roster := (map (fst K G)).comp rest.fst'
  let ordered := PathOrder.order_poly.comp (roster.prod ls)
  exact ((aug.prod ordered).comp relations).comp initial

attribute [local irreducible] prepare CutStream.rejects CutStream.runOn CutStream.finish in
theorem solveResidual_poly (cap : Nat) : ComputableInPolyTime (solveResidual cap) S O := by
  let orderInput := encPair S Ks
  let resumed := optionElimWithInput (body := fun (_ : State × Blocks) c => CutStream.finish c)
    (CutStream.runOn_poly cap) (const (encOut := O) none)
    (CutStream.finish_poly.comp (snd orderInput _))
  have run : ComputableInPolyTime
      (fun p : State × Blocks => (CutStream.runOn cap p.1 p.2).bind CutStream.finish) orderInput O :=
    resumed.of_enc_eq (fun p => by cases CutStream.runOn cap p.1 p.2 <;> rfl)
  let body := run.comp ((fst D Ks).fst'.prod (snd D Ks))
  let choose := optionElimWithInput (body := fun (p : State × Option Blocks) gs =>
    (CutStream.runOn cap p.1 gs).bind CutStream.finish)
    (snd S (encOption Ks)) (const (encOut := O) none) body
  have execute : ComputableInPolyTime
      (fun p : State × Option Blocks => p.2.bind fun gs =>
        (CutStream.runOn cap p.1 gs).bind CutStream.finish) D O :=
    choose.of_enc_eq (fun p => by cases p.2 <;> rfl)
  exact CutStream.rejects_poly.ite (const (some false)) (execute.comp prepare_poly)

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

attribute [local irreducible] attempt PathOrder.solveMixed in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly (attempt_poly cap) (PathOrder.solveMixed_poly cap)

attribute [local irreducible] solveMixed TwoEdgePaths.image in
theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  (solveMixed_poly cap).comp TwoEdgePaths.image_poly

#print axioms prepare_poly
#print axioms solveResidual_poly
#print axioms attempt_poly
#print axioms solveMixed_poly
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Overlay
