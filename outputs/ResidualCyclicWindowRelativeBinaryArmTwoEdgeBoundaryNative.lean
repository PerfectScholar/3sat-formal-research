
import ResidualCyclicWindowRelativeBinaryArmTwoEdgeBoundary
import ResidualAffineRelativeBasisNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Boundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)

set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev S := encPair G F
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev O := encOption B
private abbrev Pack := encPair U G

private theorem size_poly : ComputableInPolyTime size U U :=
  unary_add' (unary_mul' (const 3) id') (const 2)

private theorem header_poly : ComputableInPolyTime header S U :=
  unary_div' (unary_sub' ((length_list R).comp (snd G F)) (const 2)) (const 3)

private theorem separationForm_poly : ComputableInPolyTime separationForm U F := by
  let base := binary_mul' (const (encOut := N) 3) unary_to_binary
  let one := (binary_add' base (const 2)).prod (const (encOut := B) false)
  let two := (binary_add' base (const 3)).prod (const (encOut := B) false)
  have emit : ComputableInPolyTime (fun i : Nat => [(left i,false),(right i,false)]) U R :=
    cons' one (cons' two (const (encOut := R) []))
  unfold separationForm
  exact (map emit).comp range

theorem readOutside_poly :
    ComputableInPolyTime (fun p : Nat × Rows => readOutside p.1 p.2) Pack G := by
  let hide := targetNames_poly.comp (size_poly.comp (fst U G))
  unfold readOutside
  exact AffineRows.project_poly.comp ((snd U G).prod hide)

private theorem fixedRows_poly : ComputableInPolyTime fixedRows U G :=
  listAppend' quiet_poly topology_poly

attribute [local irreducible] fixedRows Implication.implies in
private theorem check_poly :
    ComputableInPolyTime (fun p : (Nat × Rows) × Rows => check p.1.1 p.1.2 p.2)
      (encPair Pack G) B := by
  let P := encPair Pack G
  let pre := fst P G
  let fixed := snd P G
  let input := pre.fst'.snd'
  let outer := pre.snd'
  let left := Implication.implies_poly.comp (input.prod fixed)
  let right := Implication.implies_poly.comp ((listAppend' outer fixed).prod input)
  let verified := bool_and' left right
  let gather := id'.prod (fixedRows_poly.comp (fst Pack G).fst')
  unfold check
  exact verified.comp gather

attribute [local irreducible] quiet separationForm in
theorem ports_poly : ComputableInPolyTime (fun p : Nat × Rows => ports p.1 p.2) Pack S := by
  let n := fst U G
  unfold ports
  exact (listAppend' (snd U G) (quiet_poly.comp n)).prod (separationForm_poly.comp n)

attribute [local irreducible] header size board readOutside check ports in
theorem recover_poly : ComputableInPolyTime recover S (encOption S) := by
  let f := snd G F
  let g := fst G F
  let shape := f.decide_eq' (board_poly.comp (size_poly.comp header_poly))
  let query := header_poly.prod g
  let init := id'.prod readOutside_poly
  let n := (fst Pack G).fst'
  let outer := snd Pack G
  let candidate := (optionSome S).comp (ports_poly.comp (n.prod outer))
  let inner := (check_poly.ite candidate (const none)).comp init
  unfold recover
  simpa only [Function.comp_apply,decide_eq_true_eq] using (shape.ite (inner.comp query) (const none))

attribute [local irreducible] AffineWidthTwo.asCNF in
theorem frame_poly : ComputableInPolyTime (fun p : State × Rows => frame p.1 p.2)
    (encPair S G) S := by
  let p := fst S G
  let a := Cofactor.AffineHorn.asCNF_poly.comp (snd S G)
  unfold frame
  exact p.fst'.prod (listAppend' p.snd' a)

attribute [local irreducible] frame AffineWidthTwo.consequences Implication.implies TwoSAT.solve
  AffineFrameConsequences.hull AffineRelativeBasis.solveGiven in
theorem finish_poly (cap : Nat) : ComputableInPolyTime (finish cap) S O := by
  let bindKnown := id'.prod (AffineWidthTwo.consequences_poly.comp (fst G F))
  let bindFrame := id'.prod frame_poly
  let keys := fst (encPair S G) S
  let framed := snd (encPair S G) S
  let covered := Implication.implies_poly.comp (keys.snd'.prod keys.fst'.fst')
  let asTwo := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp framed.snd')
  let hull := AffineFrameConsequences.hull_poly.comp framed.snd'
  let ranks := (AffineRelativeBasis.solveGiven_poly cap).comp (framed.prod hull)
  unfold finish
  exact ((covered.ite asTwo ranks).comp bindFrame).comp bindKnown

private theorem projectPorts_poly : ComputableInPolyTime AffineRelativeBasis.project S S := by
  let ns := AffineAbsorption.hidden_poly.comp (id'.prod (const (encOut := Ns) []))
  exact (AffineRows.project_poly.comp ((fst G F).prod ns)).prod (snd G F)

attribute [local irreducible] recover finish AffineRelativeBasis.project in
theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) S O := by
  have step := (finish_poly cap).comp (projectPorts_poly.comp (snd S S))
  have run := optionElimWithInput (body := fun (_ : State) p => finish cap (AffineRelativeBasis.project p))
    recover_poly (const (encOut := O) none) step
  unfold attempt
  exact run.of_enc_eq (fun s => by cases recover s <;> rfl)

theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly (attempt_poly cap) (UniformPath.PathCut.solveMixed_poly cap)

#print axioms readOutside_poly
#print axioms ports_poly
#print axioms recover_poly
#print axioms frame_poly
#print axioms finish_poly
#print axioms attempt_poly
#print axioms solveMixed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Boundary
