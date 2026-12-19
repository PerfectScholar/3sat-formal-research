import ResidualBorrowedSeparatedPairSolver
import ResidualBorrowedPairEliminationNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 2400000

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev O := encOption F
private abbrev Pair := Nat × Nat
private abbrev K := encPair N N
private abbrev Input := Rows × Pair
private abbrev E := encPair F K

attribute [local irreducible] affected mentions in
theorem separated_poly : ComputableInPolyTime (fun p : Input => separated p.1 p.2.1 p.2.2) E B := by
  let x := (snd F K).fst'
  let left := affected_poly.comp ((fst F K).prod x)
  let look : Input → Clause' → Bool := fun p r => mentions p.2.2 r
  let y := (fst E R).snd'.snd'
  let row := snd E R
  exact bool_not.comp (anyWithInput (test := look) left (mentions_poly.comp (y.prod row)))

attribute [local irreducible] sharedRows candidate affected tidy in
theorem split_candidate_poly : ComputableInPolyTime (fun p : Input => splitCandidate p.1 p.2.1 p.2.2) E F := by
  let f := fst F K
  let x := (snd F K).fst'
  let y := (snd F K).snd'
  let left := candidate_poly.comp ((affected_poly.comp (f.prod x)).prod x)
  let right := candidate_poly.comp ((affected_poly.comp (f.prod y)).prod y)
  exact tidy_poly.comp (listAppend' (listAppend' shared_rows_poly left) right)

attribute [local irreducible] separated eligiblePair splitCandidate narrow in
theorem attempt_split_poly : ComputableInPolyTime (fun p : Input => attemptSplit p.1 p.2.1 p.2.2) E O := by
  let oldLen := (length_list R).comp (fst F K)
  let newLen := (length_list R).comp split_candidate_poly
  let fits := bool_and' (narrow_poly.comp split_candidate_poly) (unary_le' newLen oldLen)
  exact (bool_and' eligible_pair_poly separated_poly).ite
    (fits.ite ((optionSome F).comp split_candidate_poly) (const none)) (const none)

attribute [local irreducible] pairs attemptSplit in
theorem next_split_poly : ComputableInPolyTime nextSplit F O :=
  findSome_poly pairs_poly attempt_split_poly

attribute [local irreducible] BoundedElimination.next nextPair nextSplit in
theorem next_expanded_poly : ComputableInPolyTime nextExpanded F O := by
  let offered := (optionSome F).comp (snd F F)
  have pairMachine := optionElimWithInput (body := fun (_ : Rows) (g : Rows) => some g)
    next_split_poly next_pair_poly offered
  have preferred : ComputableInPolyTime (fun f => (nextSplit f).orElse fun _ => nextPair f) F O := by
    apply pairMachine.of_enc_eq
    intro f
    cases nextSplit f <;> simp
  have machine := optionElimWithInput (body := fun (_ : Rows) (g : Rows) => some g)
    BoundedElimination.next_poly preferred offered
  apply machine.of_enc_eq
  intro f
  cases h : BoundedElimination.next f <;> simp [nextExpanded,h]

attribute [local irreducible] nextExpanded in
theorem expanded_step_poly : ComputableInPolyTime expandedStep F F :=
  optionGetDWithInput next_expanded_poly id'

private def boundedState (root : Rows) (_ : Nat) (state : Rows) : Prop :=
  state.length ≤ root.length ∧ state.vars ⊆ root.vars ∧ (state = root ∨ narrow state = true)

private theorem preserve_bound {root f : Rows} {k : Nat} (prev : boundedState root k f) :
    boundedState root (k + 1) (expandedStep f) := by
  obtain ⟨count,names,shape⟩ := prev
  obtain ⟨_,short,sub,conforms⟩ := expanded_step_invariants f
  refine ⟨short.trans count,fun _ used => names (sub used),?_⟩
  rcases conforms with same | thin
  · rw [same]
    exact shape
  · exact Or.inr thin

theorem expanded_close_poly : ComputableInPolyTime expandedClose F F :=
  (iterate_spec ((length_list N).comp pivots_poly) id' expanded_step_poly boundedState
    (fun _ => ⟨le_rfl,fun _ h => h,Or.inl rfl⟩) (fun _ _ _ _ => preserve_bound)
    BoundedElimination.state_bound_poly (fun _ _ _ _ h => BoundedElimination.state_bits_bound h.1 h.2.1 h.2.2)).1

attribute [local irreducible] expandedClose binaryReady in
theorem try_raw_poly (rankCap localCap : Nat) : ComputableInPolyTime (tryRaw rankCap localCap) F (encOption B) := by
  let binary := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp expanded_close_poly)
  let fallback := (Reachable.tryCNF_poly rankCap localCap).comp expanded_close_poly
  exact (BoundedElimination.close_binary_poly.comp expanded_close_poly).ite binary fallback



#print axioms separated_poly
#print axioms split_candidate_poly
#print axioms attempt_split_poly
#print axioms next_split_poly
#print axioms next_expanded_poly
#print axioms expanded_step_poly
#print axioms expanded_close_poly
#print axioms try_raw_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated
