import ResidualBorrowedCoverMixedClosureSolver
import ResidualBorrowedCoverMixedClosureTapeNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 1100000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J
private abbrev Ns := encList N
private abbrev Q := encPair F (encPair Ns Js)
private abbrev E := encPair N (encOption (encPair (encOption Js) (encOption Js)))
private abbrev Plan := encList E
private abbrev Tape := encList Q
private abbrev StateEnc := encPair B (encPair Q Tape)
private abbrev Values := encOption Ns
private abbrev Out := encOption Values
private abbrev Recovery := encPair Ns Tape

private theorem admitted_cost : ComputableInPolyTime admitted Q Plan :=
  filterWithInput (test := fun (_ : Query) (e : Entry) => e.2.isSome) mode_plan_poly
    (optionIsSome (snd Q E).snd')

attribute [local irreducible] recoverNames admitted compileModes in
theorem replay_poly :
    ComputableInPolyTime (fun p : List Nat × Query => replay p.1 p.2) (encPair Ns Q) Ns := by
  let root := encPair Ns Q
  let q := snd Ns Q
  let plan := admitted_cost.comp q
  let base := compile_modes_poly.comp (q.fst'.prod plan)
  let decoded := recover_names_poly.comp (((q.prod plan).prod base).prod (fst Ns Q))
  let names := (map (fst N (encPair R R))).comp q.snd'.snd'
  exact filterWithInput (test := fun (p : List Nat × Query) n =>
    (recoverNames p.2 (admitted p.2) (baseFor p.2) p.1).contains n) names
    (contains (decoded.comp (fst root N)) (snd root N))

attribute [local irreducible] replay in
theorem replay_tape_poly :
    ComputableInPolyTime (fun p : List Nat × List Query => p.2.foldl replay p.1) Recovery Ns := by
  apply foldlWithInput_of_bounded_growth (list := Prod.snd) (init := Prod.fst)
    (step := fun (_ : List Nat × List Query) vs q => replay vs q) (fst Ns Tape)
  · let args := encPair Recovery Ns
    let flow := (fst args Q).snd'.prod (snd args Q)
    exact ⟨snd Ns Tape,replay_poly.comp flow,inferInstance,inferInstance⟩
  · refine ⟨PolyBounded.self,?_⟩
    intro p state q onTape
    have encodedNames : (Ns (q.2.2.map Prod.fst)).length ≤ (Js q.2.2).length :=
      length_encList_map_le _ _ (fun j _ => length_le_encPair_left N (encPair R R) j)
    have qm : (Js q.2.2).length ≤ (Q q).length :=
      (length_le_encPair_right Ns Js q.2).trans (length_le_encPair_right F (encPair Ns Js) q)
    have frame := (length_le_encList_of_mem Q onTape).trans (length_le_encPair_right Ns Tape p)
    have out : (Ns (replay state q)).length ≤ ((encPair Ns Tape) p).length :=
      (length_encList_sublist N (replay_names_sublist state q)).trans (encodedNames.trans (qm.trans frame))
    omega

attribute [local irreducible] runWithModes replay in
private theorem finish_closed_poly : ComputableInPolyTime finishClosed StateEnc Out := by
  let state := id' (encIn := StateEnc)
  let q := state.snd'.fst'
  let outside := run_with_modes_poly.comp q
  let input := encPair StateEnc Values
  let inner := fst input Ns
  let values := snd input Ns
  let repair := replay_tape_poly.comp (values.prod inner.fst'.snd'.snd')
  let done := (optionSome Values).comp ((optionSome Ns).comp repair)
  let second := optionElimWithInput
    (body := fun (p : ClosureState × Option (List Nat)) values =>
      some (some (p.1.2.2.foldl replay values))) (snd StateEnc Values) (const (some none)) done
  have answer : ComputableInPolyTime (fun p : ClosureState × Option (List Nat) =>
      match p.2 with
      | none => some none
      | some values => some (some (p.1.2.2.foldl replay values))) input Out := by
    apply second.of_enc_eq
    intro p
    cases p.2 <;> rfl
  let pick := optionElimWithInput
    (body := fun (s : ClosureState) r =>
      match r with
      | none => some none
      | some values => some (some (s.2.2.foldl replay values))) outside (const none) answer
  have done : ComputableInPolyTime (fun s : ClosureState =>
      match runWithModes s.2.1 with
      | none => none
      | some none => some none
      | some (some vs) => some (some (s.2.2.foldl replay vs))) StateEnc Out := by
    apply pick.of_enc_eq
    intro s
    change Out (match runWithModes s.2.1 with
      | none => none
      | some none => some none
      | some (some vs) => some (some (s.2.2.foldl replay vs))) =
        Out (Option.elim (runWithModes s.2.1) none fun r => match r with
          | none => some none
          | some v => some (some (s.2.2.foldl replay v)))
    cases runWithModes s.2.1 with
    | none => rfl
    | some r => cases r <;> rfl
  exact state.fst'.ite (const (some none)) done

attribute [local irreducible] closed finishClosed runMixed in
theorem run_closed_poly : ComputableInPolyTime runClosed Q Out := by
  let ready := finish_closed_poly.comp closed_poly
  let select := optionElimWithInput (body := fun (_ : Query) r => some r)
    ready run_mixed_poly ((optionSome Values).comp (snd Q Values))
  apply select.of_enc_eq
  intro q
  change Out (match finishClosed (closed q) with
    | none => runMixed q
    | some r => some r) =
      Out (Option.elim (finishClosed (closed q)) (runMixed q) some)
  cases finishClosed (closed q) <;> rfl

private theorem count_poly : ComputableInPolyTime (fun f : Rows => (domains f).length) F Y :=
  ((length_list N).comp inventory_poly).of_enc_eq (fun _ => by simp)

attribute [local irreducible] runClosed close catalogue in
theorem solve_mixed_closure_poly : ComputableInPolyTime solveMixedClosure F Out := by
  let table := ChainMatching.Resources.collisionTable_poly
  let prepared := (table.prod count_poly).prod catalogue_poly
  let live := close_poly.comp prepared
  exact legal_poly.ite (run_closed_poly.comp (table.prod (inventory_poly.prod live))) (const none)

#print axioms replay_poly
#print axioms replay_tape_poly
#print axioms run_closed_poly
#print axioms solve_mixed_closure_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure
