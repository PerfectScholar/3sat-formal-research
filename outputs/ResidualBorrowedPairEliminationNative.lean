import ResidualBorrowedPairEliminationSolver
import ResidualBorrowedBoundedEliminationNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs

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
private abbrev O := encOption F
private abbrev Pair := Nat × Nat
private abbrev K := encPair N N
private abbrev Input := Rows × Pair
private abbrev E := encPair F K

attribute [local irreducible] mentions in
private theorem mentions_either_poly :
    ComputableInPolyTime (fun p : Pair × Clause' => mentionsEither p.1.1 p.1.2 p.2)
      (encPair K R) B := by
  let names := fst K R
  let row := snd K R
  exact bool_or' (mentions_poly.comp (names.fst'.prod row))
    (mentions_poly.comp (names.snd'.prod row))

attribute [local irreducible] mentionsEither in
theorem shared_rows_poly : ComputableInPolyTime (fun p : Input => sharedRows p.1 p.2.1 p.2.2) E F := by
  let test : Input → Clause' → Bool := fun p r => !mentionsEither p.2.1 p.2.2 r
  let args := (fst E R).snd'.prod (snd E R)
  exact filterWithInput (test := test) (fst F K) (bool_not.comp (mentions_either_poly.comp args))

attribute [local irreducible] mentionsEither in
theorem local_rows_poly : ComputableInPolyTime (fun p : Input => localRows p.1 p.2.1 p.2.2) E F := by
  let test : Input → Clause' → Bool := fun p r => mentionsEither p.2.1 p.2.2 r
  let args := (fst E R).snd'.prod (snd E R)
  exact filterWithInput (test := test) (fst F K) (mentions_either_poly.comp args)

attribute [local irreducible] tidy CNF.restrict in
private theorem cofactor_poly (a b : Bool) :
    ComputableInPolyTime (fun p : Input => cofactor p.1 p.2.1 p.2.2 a b) E F := by
  let names := snd F K
  let one := TwoTerminal.restrict_poly.comp ((fst F K).prod (names.fst'.prod (const a)))
  let two := TwoTerminal.restrict_poly.comp (one.prod (names.snd'.prod (const b)))
  exact tidy_poly.comp two

attribute [local irreducible] tidy join in
private theorem merge_poly :
    ComputableInPolyTime (fun p : Rows × (Rows × Rows) => merge p.1 p.2.1 p.2.2)
      (encPair F (encPair F F)) F :=
  tidy_poly.comp join_poly

attribute [local irreducible] cofactor merge in
private theorem half_poly (a : Bool) :
    ComputableInPolyTime (fun p : Rows × Input => pairHalf p.1 p.2.1 p.2.2.1 p.2.2.2 a)
      (encPair F E) F := by
  let input := snd F E
  let left := (cofactor_poly a false).comp input
  let right := (cofactor_poly a true).comp input
  exact merge_poly.comp ((fst F E).prod (left.prod right))

attribute [local irreducible] sharedRows localRows tidy pairHalf merge in
theorem pair_candidate_poly :
    ComputableInPolyTime (fun p : Input => pairCandidate p.1 p.2.1 p.2.2) E F := by
  let base := tidy_poly.comp shared_rows_poly
  let body := local_rows_poly.prod (snd F K)
  let args := base.prod body
  let left := (half_poly false).comp args
  let right := (half_poly true).comp args
  exact listAppend' base (merge_poly.comp (base.prod (left.prod right)))

private theorem vars_poly : ComputableInPolyTime (CNF.vars : Rows → List Nat) F (encList N) :=
  (map (fst N B)).comp (flatten L)

attribute [local irreducible] CNF.vars narrow in
theorem eligible_pair_poly :
    ComputableInPolyTime (fun p : Input => eligiblePair p.1 p.2.1 p.2.2) E B := by
  let rows := fst F K
  let names := vars_poly.comp rows
  let x := (snd F K).fst'
  let y := (snd F K).snd'
  let distinct := bool_not.comp (beq x y)
  let guard := bool_and' (narrow_poly.comp rows) distinct
  exact bool_and' (bool_and' guard (contains names x)) (contains names y)

attribute [local irreducible] eligiblePair pairCandidate narrow in
theorem attempt_pair_poly :
    ComputableInPolyTime (fun p : Input => attemptPair p.1 p.2.1 p.2.2) E O := by
  let oldLen := (length_list R).comp (fst F K)
  let newLen := (length_list R).comp pair_candidate_poly
  let fits := bool_and' (narrow_poly.comp pair_candidate_poly) (unary_le' newLen oldLen)
  exact eligible_pair_poly.ite
    (fits.ite ((optionSome F).comp pair_candidate_poly) (const none)) (const none)

theorem pairs_poly : ComputableInPolyTime pairs F (encList K) := by
  let names := encList N
  let emit : List Nat → Nat → List Pair := fun ns x => ns.map (fun y => (x,y))
  let make : (List Nat × Nat) → Nat → Pair := fun p y => (p.2,y)
  let context := encPair names N
  have emit_poly : ComputableInPolyTime (fun p : List Nat × Nat => emit p.1 p.2) context (encList K) :=
    mapWithInput (f := make) (fst names N) ((fst context N).snd'.prod (snd context N))
  exact (flatMapWithInput (f := emit) id' emit_poly).comp pivots_poly

attribute [local irreducible] pairs attemptPair in
theorem next_pair_poly : ComputableInPolyTime nextPair F O :=
  findSome_poly pairs_poly attempt_pair_poly

attribute [local irreducible] BoundedElimination.next nextPair in
theorem next_block_poly : ComputableInPolyTime nextBlock F O := by
  have machine := optionElimWithInput (body := fun (_ : Rows) (g : Rows) => some g)
    BoundedElimination.next_poly next_pair_poly ((optionSome F).comp (snd F F))
  apply machine.of_enc_eq
  intro f
  cases h : BoundedElimination.next f <;> simp [nextBlock,h]

attribute [local irreducible] nextBlock in
theorem block_step_poly : ComputableInPolyTime blockStep F F :=
  optionGetDWithInput next_block_poly id'

private def boundedState (root : Rows) (_ : Nat) (state : Rows) : Prop :=
  state.length ≤ root.length ∧ state.vars ⊆ root.vars ∧ (state = root ∨ narrow state = true)

private theorem preserve_bound {root f : Rows} {k : Nat} (prev : boundedState root k f) :
    boundedState root (k + 1) (blockStep f) := by
  obtain ⟨count,names,shape⟩ := prev
  obtain ⟨_,short,sub,conforms⟩ := block_step_invariants f
  refine ⟨short.trans count,fun _ used => names (sub used),?_⟩
  rcases conforms with same | thin
  · rw [same]
    exact shape
  · exact Or.inr thin

theorem block_close_poly : ComputableInPolyTime blockClose F F :=
  (iterate_spec ((length_list N).comp pivots_poly) id' block_step_poly boundedState
    (fun _ => ⟨le_rfl,fun _ h => h,Or.inl rfl⟩) (fun _ _ _ _ => preserve_bound)
    BoundedElimination.state_bound_poly (fun _ _ _ _ h => BoundedElimination.state_bits_bound h.1 h.2.1 h.2.2)).1

attribute [local irreducible] blockClose binaryReady in
theorem try_raw_poly (rankCap localCap : Nat) : ComputableInPolyTime (tryRaw rankCap localCap) F (encOption B) := by
  let binary := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp block_close_poly)
  let fallback := (Reachable.tryCNF_poly rankCap localCap).comp block_close_poly
  exact (BoundedElimination.close_binary_poly.comp block_close_poly).ite binary fallback


#print axioms pair_candidate_poly
#print axioms attempt_pair_poly
#print axioms next_pair_poly
#print axioms next_block_poly
#print axioms block_step_poly
#print axioms block_close_poly
#print axioms try_raw_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs
