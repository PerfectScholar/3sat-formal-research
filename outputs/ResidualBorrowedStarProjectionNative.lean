import ResidualBorrowedStarProjectionSolver
import ResidualBorrowedFrameRecognitionNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples (filterMapWith)

set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev O := encOption R
private abbrev Fn := encPair F N
private abbrev Ctx := encPair F F
private abbrev Q := encPair Ctx N
private abbrev Ask := (CNF Nat × CNF Nat) × Nat
private abbrev RowInput := (CNF Nat × CNF Nat) × Key
private abbrev RowEncoding := encPair Ctx R

private theorem uses_poly : ComputableInPolyTime (fun p : Nat × Key => uses p.1 p.2) (encPair N R) B := by
  let matchName : (Nat × Key) → Lit → Bool := fun p l => l.1 == p.1
  let name := (fst (encPair N R) L).fst'
  let literal := (snd (encPair N R) L).fst'
  exact anyWithInput (test := matchName) (snd N R) (beq literal name)

private theorem touches_poly : ComputableInPolyTime (fun p : Nat × Arc => touches p.1 p.2) (encPair N E) B := by
  let h := fst N E
  let e := snd N E
  exact bool_or' (beq e.fst' h) (beq e.snd' h)

private theorem other_poly : ComputableInPolyTime (fun p : Nat × Arc => other p.1 p.2) (encPair N E) N := by
  let h := fst N E
  let e := snd N E
  exact (beq e.fst' h).ite e.snd' e.fst'

attribute [local irreducible] entrances in
private theorem incoming_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => incoming p.1 p.2) Fn Ns := by
  let h := (fst Fn E).snd'
  let e := snd Fn E
  let arcs := Recognized.entrances_poly.comp (fst F N)
  let same : (CNF Nat × Nat) → Arc → Bool := fun p a => a.2 == p.2
  let filtered := filterWithInput (test := same) arcs (beq e.snd' h)
  exact (AutarkyProfile.dedup_poly N).comp (((map (fst N N))).comp filtered)

attribute [local irreducible] negativeEdges touches other in
private theorem outgoing_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => outgoing p.1 p.2) Fn Ns := by
  let h := (fst Fn E).snd'
  let e := snd Fn E
  let arcs := Recognized.negatives_poly.comp (fst F N)
  let hit : (CNF Nat × Nat) → Arc → Bool := fun p a => touches p.2 a
  let filterHit := filterWithInput (test := hit) arcs (touches_poly.comp (h.prod e))
  let emit : (CNF Nat × Nat) → Arc → Nat := fun p a => other p.2 a
  exact (AutarkyProfile.dedup_poly N).comp (mapWithInput (f := emit) filterHit (other_poly.comp (h.prod e)))

private theorem small_input_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => smallInput p.1 p.2) Fn B :=
  unary_le' ((length_list N).comp incoming_poly) (const 1)

private theorem small_output_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => smallOutput p.1 p.2) Fn B :=
  unary_le' ((length_list N).comp outgoing_poly) (const 1)

private abbrev AllowedInput := (List Arc × Nat) × Key
private abbrev D := encPair (encPair Es N) R

attribute [local irreducible] internal uses ingress endpoints isEntrance isNegative touches other in
private theorem supported_poly :
    ComputableInPolyTime (fun p : AllowedInput => supportedAt p.1.1 p.1.2 p.2) D B := by
  let ctx := fst (encPair Es N) R
  let es := ctx.fst'
  let h := ctx.snd'
  let r := snd (encPair Es N) R
  let ent := Recognized.ingress_poly.comp r
  let edge := Recognized.endpoints_poly.comp r
  let forEnter := bool_and' (beq ent.snd' h)
    (bool_not.comp (Recognized.internal_poly.comp (es.prod ent.fst')))
  let otherName := other_poly.comp (h.prod edge)
  let forExit := bool_and' (bool_and' (Recognized.negative_poly.comp r) (touches_poly.comp (h.prod edge)))
    (bool_not.comp (Recognized.internal_poly.comp (es.prod otherName)))
  exact (uses_poly.comp (h.prod r)).ite ((Recognized.entrance_poly.comp r).ite forEnter forExit) (const true)

attribute [local irreducible] internal smallInput smallOutput entrances uses supportedAt in
theorem selected_poly : ComputableInPolyTime (fun p : Ask => selected p.1.1 p.1.2 p.2) Q B := by
  let context := fst Ctx N
  let frame := context.fst'
  let mixed := context.snd'
  let h := snd Ctx N
  let es := Recognized.entrances_poly.comp frame
  let mr := fst Q R
  let r := snd Q R
  let marked : Ask → Key → Bool := fun p c => uses p.2 c
  let usedByMixed := anyWithInput (test := marked) mixed (uses_poly.comp (mr.snd'.prod r))
  let fits : Ask → Key → Bool := fun p c => supportedAt (entrances p.1.1) p.2 c
  have shape : ComputableInPolyTime (fun p : Ask × Key => fits p.1 p.2) (encPair Q R) B :=
    supported_poly.comp (((es.prod h).comp mr).prod r)
  let hasSmallSide := bool_or' (small_input_poly.comp (frame.prod h)) (small_output_poly.comp (frame.prod h))
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_not.comp (beq h (const 3)))
    (Recognized.internal_poly.comp (es.prod h))) (bool_not.comp usedByMixed))
      (allWithInput (test := fits) frame shape)) hasSmallSide

attribute [local irreducible] selected in
private theorem touched_poly :
    ComputableInPolyTime (fun p : RowInput => touched p.1.1 p.1.2 p.2) RowEncoding B := by
  let check : RowInput → Lit → Bool := fun p l => selected p.1.1 p.1.2 l.1
  let ctx := (fst RowEncoding L).fst'
  let h := (snd RowEncoding L).fst'
  exact anyWithInput (test := check) (snd Ctx R) (selected_poly.comp (ctx.prod h))

attribute [local irreducible] selected in
private theorem active_ends_poly :
    ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Arc => activeEnds p.1.1 p.1.2 p.2)
      (encPair Ctx E) E := by
  let frame := fst Ctx E
  let e := snd Ctx E
  exact (selected_poly.comp (frame.prod e.fst')).ite e (e.snd'.prod e.fst')

attribute [local irreducible] activeEnds touched smallInput incoming outgoing isEntrance ingress endpoints
    normalizedNegative in
theorem project_row_poly :
    ComputableInPolyTime (fun p : RowInput => projectRow p.1.1 p.1.2 p.2) RowEncoding O := by
  let input := fst Ctx R
  let frame := input.fst'
  let row := snd Ctx R
  let ent := Recognized.ingress_poly.comp row
  let negative := Recognized.endpoints_poly.comp row
  let active := active_ends_poly.comp (input.prod negative)
  let ctx := fst RowEncoding N
  let newName := snd RowEncoding N
  have head : ComputableInPolyTime (List.head? (α := Nat)) Ns (encOption N) := ComputableInPolyTime.head? N
  let exitName := head.comp (outgoing_poly.comp (frame.prod ent.snd'))
  let enterName := head.comp (incoming_poly.comp (frame.prod active.fst'))
  let useExit : RowInput → Nat → Key := fun p b => normalizedNegative ((ingress p.2).1,b)
  let useEnter : RowInput → Nat → Key := fun p a => normalizedNegative (a,(activeEnds p.1.1 p.1.2 (endpoints p.2)).2)
  have exitRow : ComputableInPolyTime (fun p : RowInput × Nat => useExit p.1 p.2) (encPair RowEncoding N) R :=
    Recognized.normalized_negative_poly.comp ((ent.fst'.comp ctx).prod newName)
  have enterRow : ComputableInPolyTime (fun p : RowInput × Nat => useEnter p.1 p.2) (encPair RowEncoding N) R :=
    Recognized.normalized_negative_poly.comp (newName.prod (active.snd'.comp ctx))
  let changesEnter := (small_input_poly.comp (frame.prod ent.snd')).ite (const (encOut := O) none)
    (optionMapWithInput (f := useExit) exitName exitRow)
  let changesExit := (small_input_poly.comp (frame.prod active.fst')).ite
    (optionMapWithInput (f := useEnter) enterName enterRow) (const (encOut := O) none)
  exact touched_poly.ite ((Recognized.entrance_poly.comp row).ite changesEnter changesExit)
    ((optionSome R).comp row)

attribute [local irreducible] projectRow in
theorem project_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => project p.1 p.2) Ctx F :=
  (AutarkyProfile.dedup_poly R).comp (filterMapWith
    (model := fun (p : CNF Nat × CNF Nat) r => projectRow p.1 p.2 r) (fst F F) project_row_poly)

attribute [local irreducible] project in
theorem try_raw_poly (rankCap localCap : Nat) :
    ComputableInPolyTime (tryRaw rankCap localCap) F (encOption B) :=
  (Reachable.tryCNF_poly rankCap localCap).comp (project_poly.comp (id'.prod (const [])))

#print axioms selected_poly
#print axioms project_row_poly
#print axioms project_poly
#print axioms try_raw_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars
