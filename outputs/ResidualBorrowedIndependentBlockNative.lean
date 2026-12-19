import ResidualBorrowedIndependentBlockSolver
import ResidualBorrowedSeparatedPairNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 2400000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev S := encList N
private abbrev O := encOption F
private abbrev E := encPair F S
private abbrev H := encPair S R
private abbrev Pair := Nat × Nat
private abbrev K := encPair N N
private abbrev Q := encPair F N

attribute [local irreducible] mentions in
private theorem hits_poly : ComputableInPolyTime (fun p : List Nat × Clause' => hits p.1 p.2) H S := by
  let test : (List Nat × Clause') → Nat → Bool := fun p v => mentions v p.2
  let args := (snd H N).prod (fst H N).snd'
  exact filterWithInput (test := test) (fst S R) (mentions_poly.comp args)

private theorem is_empty_poly : ComputableInPolyTime (List.isEmpty : List Nat → Bool) S B := by
  apply (beq (length_list N) (const 0)).of_enc_eq
  intro xs
  cases xs <;> rfl

attribute [local irreducible] hits in
theorem disjoint_rows_poly : ComputableInPolyTime (fun p : Rows × List Nat => disjointRows p.1 p.2) E B := by
  let test : (Rows × List Nat) → Clause' → Bool := fun p r => decide ((hits p.2 r).length ≤ 1)
  let args := (fst E R).snd'.prod (snd E R)
  let count := (length_list N).comp (hits_poly.comp args)
  exact allWithInput (test := test) (fst F S) (unary_le' count (const 1))

attribute [local irreducible] hits List.isEmpty in
theorem outside_poly : ComputableInPolyTime (fun p : Rows × List Nat => outside p.1 p.2) E F := by
  let test : (Rows × List Nat) → Clause' → Bool := fun p r => (hits p.2 r).isEmpty
  let args := (fst E R).snd'.prod (snd E R)
  exact filterWithInput (test := test) (fst F S) (is_empty_poly.comp (hits_poly.comp args))

attribute [local irreducible] candidate affected in
theorem local_projection_poly :
    ComputableInPolyTime (fun p : Rows × Nat => localProjection p.1 p.2) Q F :=
  candidate_poly.comp (affected_poly.prod (snd F N))

attribute [local irreducible] outside localProjection tidy in
theorem block_candidate_poly :
    ComputableInPolyTime (fun p : Rows × List Nat => blockCandidate p.1 p.2) E F := by
  let args := (fst E N).fst'.prod (snd E N)
  let make : (Rows × List Nat) → Nat → Rows := fun p v => localProjection p.1 v
  let parts := flatMapWithInput (f := make) (snd F S) (local_projection_poly.comp args)
  exact tidy_poly.comp (listAppend' outside_poly parts)

private theorem vars_poly : ComputableInPolyTime (CNF.vars : Rows → List Nat) F S :=
  (map (fst N B)).comp (flatten L)

attribute [local irreducible] narrow disjointRows CNF.vars List.isEmpty in
theorem eligible_block_poly :
    ComputableInPolyTime (fun p : Rows × List Nat => eligibleBlock p.1 p.2) E B := by
  let within : (Rows × List Nat) → Nat → Bool := fun p v => p.1.vars.contains v
  let names := vars_poly.comp (fst E N).fst'
  let allPresent := allWithInput (test := within) (snd F S) (contains names (snd E N))
  let width := narrow_poly.comp (fst F S)
  let nonempty := bool_not.comp (is_empty_poly.comp (snd F S))
  exact bool_and' (bool_and' (bool_and' width nonempty) allPresent) disjoint_rows_poly

attribute [local irreducible] eligibleBlock blockCandidate narrow in
theorem attempt_block_poly :
    ComputableInPolyTime (fun p : Rows × List Nat => attemptBlock p.1 p.2) E O := by
  let before := (length_list R).comp (fst F S)
  let after := (length_list R).comp block_candidate_poly
  let fits := bool_and' (narrow_poly.comp block_candidate_poly) (unary_le' after before)
  exact eligible_block_poly.ite
    (fits.ite ((optionSome F).comp block_candidate_poly) (const none)) (const none)

theorem precedes_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Nat => precedes p.1.1 p.1.2 p.2)
      (encPair K N) B := by
  let cut := (fst K N).fst'
  let x := (fst K N).snd'
  let y := snd K N
  let frontX := binary_le' cut x
  let frontY := binary_le' cut y
  exact (beq frontX frontY).ite (binary_le' x y) frontX

attribute [local irreducible] mentions precedes in
private theorem local_minimum_poly :
    ComputableInPolyTime (fun p : Rows × Pair => localMinimum p.1 p.2.1 p.2.2) (encPair F K) B := by
  let inp := encPair F K
  let rowInp := encPair inp R
  let test : (Rows × Pair) → Clause' → Bool :=
    fun p r => !mentions p.2.2 r || r.all (fun l => precedes p.2.1 p.2.2 l.1)
  let names := (fst inp R).snd'
  let row := snd inp R
  let containsPivot := mentions_poly.comp (names.snd'.prod row)
  let check : ((Rows × Pair) × Clause') → Literal Nat → Bool :=
    fun p l => precedes p.1.2.1 p.1.2.2 l.1
  let args := ((fst rowInp L).fst'.snd').prod (snd rowInp L).fst'
  let earlier := allWithInput (test := check) row (precedes_poly.comp args)
  exact allWithInput (test := test) (fst F K) (bool_or' (bool_not.comp containsPivot) earlier)

attribute [local irreducible] pivots localMinimum in
theorem choose_block_poly :
    ComputableInPolyTime (fun p : Rows × Nat => chooseBlock p.1 p.2) Q S := by
  let test : (Rows × Nat) → Nat → Bool := fun p v => localMinimum p.1 p.2 v
  let input := fst Q N
  let args := input.fst'.prod (input.snd'.prod (snd Q N))
  exact filterWithInput (test := test) (pivots_poly.comp (fst F N)) (local_minimum_poly.comp args)

attribute [local irreducible] chooseBlock attemptBlock in
private theorem attempt_cut_poly : ComputableInPolyTime (fun p : Rows × Nat => attemptCut p.1 p.2) Q O := by
  let room := unary_le' (const 3) ((length_list N).comp choose_block_poly)
  apply (room.ite (attempt_block_poly.comp ((fst F N).prod choose_block_poly)) (const none)).of_enc_eq
  intro p
  simp [attemptCut]

attribute [local irreducible] pivots attemptCut in
theorem next_batch_poly : ComputableInPolyTime nextBatch F O :=
  findSome_poly pivots_poly attempt_cut_poly

attribute [local irreducible] BoundedElimination.next nextBatch Separated.nextExpanded in
theorem next_batch_or_prior_poly : ComputableInPolyTime nextBatchOrPrior F O := by
  let offered := (optionSome F).comp (snd F F)
  have groupMachine := optionElimWithInput (body := fun (_ : Rows) (g : Rows) => some g)
    next_batch_poly Separated.next_expanded_poly offered
  have preferred : ComputableInPolyTime (fun f => (nextBatch f).orElse fun _ => Separated.nextExpanded f) F O := by
    apply groupMachine.of_enc_eq
    intro f
    cases nextBatch f <;> simp
  have machine := optionElimWithInput (body := fun (_ : Rows) (g : Rows) => some g)
    BoundedElimination.next_poly preferred offered
  apply machine.of_enc_eq
  intro f
  cases h : BoundedElimination.next f <;> simp [nextBatchOrPrior,h]

attribute [local irreducible] nextBatchOrPrior in
theorem batch_step_poly : ComputableInPolyTime batchStep F F :=
  optionGetDWithInput next_batch_or_prior_poly id'

private def boundedState (root : Rows) (_ : Nat) (state : Rows) : Prop :=
  state.length ≤ root.length ∧ state.vars ⊆ root.vars ∧ (state = root ∨ narrow state = true)

private theorem preserve_bound {root f : Rows} {k : Nat} (prev : boundedState root k f) :
    boundedState root (k + 1) (batchStep f) := by
  obtain ⟨count,names,shape⟩ := prev
  obtain ⟨_,short,sub,conforms⟩ := batch_step_invariants f
  refine ⟨short.trans count,fun _ used => names (sub used),?_⟩
  rcases conforms with same | thin
  · rw [same]
    exact shape
  · exact Or.inr thin

theorem batch_close_poly : ComputableInPolyTime batchClose F F :=
  (iterate_spec ((length_list N).comp pivots_poly) id' batch_step_poly boundedState
    (fun _ => ⟨le_rfl,fun _ h => h,Or.inl rfl⟩) (fun _ _ _ _ => preserve_bound)
    BoundedElimination.state_bound_poly (fun _ _ _ _ h => BoundedElimination.state_bits_bound h.1 h.2.1 h.2.2)).1

attribute [local irreducible] batchClose binaryReady in
theorem try_raw_poly (rankCap localCap : Nat) : ComputableInPolyTime (tryRaw rankCap localCap) F (encOption B) := by
  let binary := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp batch_close_poly)
  let fallback := (Reachable.tryCNF_poly rankCap localCap).comp batch_close_poly
  exact (BoundedElimination.close_binary_poly.comp batch_close_poly).ite binary fallback




#print axioms disjoint_rows_poly
#print axioms block_candidate_poly
#print axioms attempt_block_poly
#print axioms precedes_poly
#print axioms choose_block_poly
#print axioms next_batch_poly
#print axioms next_batch_or_prior_poly
#print axioms batch_step_poly
#print axioms batch_close_poly
#print axioms try_raw_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks
