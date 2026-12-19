import ResidualBorrowedCoverHornSolver
import ResidualBorrowedCoverChoiceNative
import ResidualHornOrientationNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 2600000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev S := encList N
private abbrev O := encOption F
private abbrev E := encPair N F
private abbrev K := encList E
private abbrev G := encPair R GuardImplicationTable.encRows
private abbrev X := encPair F (encPair K G)
private abbrev Q := encPair F K
private abbrev U := encPair R F
private abbrev D := encPair U S
private abbrev Carried := Clause' × (Clause' × List Nat)
private abbrev Carry := encPair R (encPair R S)
private abbrev Marked := Clause' × (Clause' × (List Nat × List Nat))
private abbrev Marks := encPair R (encPair R (encPair S S))

private theorem paint_poly : ComputableInPolyTime
    (fun p : Clause' × Rows => PolarityChange.formula (fun v => p.1.contains (v,true)) p.2)
      (encPair R F) F := by
  let inp := encPair R F
  let slice := encPair inp R
  let litInput := encPair slice L
  let out := snd slice L
  let flag := out.fst'.prod (const (encOut := B) true)
  let flip := contains (fst slice L).fst'.fst' flag
  have one : ComputableInPolyTime
      (fun p : ((Clause' × Rows) × Clause') × Literal Nat =>
        PolarityChange.lit (fun v => p.1.1.1.contains (v,true)) p.2) litInput L :=
    out.fst'.prod (flip.ite (bool_not.comp out.snd') out.snd')
  have row : ComputableInPolyTime (fun p : (Clause' × Rows) × Clause' =>
      PolarityChange.row (fun v => p.1.1.contains (v,true)) p.2) slice R :=
    mapWithInput (snd inp R) one
  exact mapWithInput (snd R F) row

private theorem marked_read_poly :
    ComputableInPolyTime (fun p : Marked × Nat => readTrail p.1.1
      (fun v => SignedPropagationSubstitution.signedValue (p.1.2.2.1.contains v) (p.1.2.1.contains (v,true)))
      p.2) (encPair Marks N) B := by
  let v := snd Marks N
  let src := fst Marks N
  let pos := v.prod (const (encOut := B) true)
  let neg := v.prod (const (encOut := B) false)
  let on := contains src.fst' pos
  let off := contains src.fst' neg
  let bit := contains src.snd'.snd'.fst' v
  let flip := contains src.snd'.fst' pos
  exact on.ite (const true) (off.ite (const false) (flip.ite (bool_not.comp bit) bit))

private theorem marks_filter_poly : ComputableInPolyTime (fun p : Marked =>
    p.2.2.2.filter (readTrail p.1 (fun v =>
      SignedPropagationSubstitution.signedValue (p.2.2.1.contains v) (p.2.1.contains (v,true))))) Marks S :=
  filterWithInput (snd R (encPair R (encPair S S))).snd'.snd' marked_read_poly

attribute [local irreducible] readTrail in
private theorem finish_poly : ComputableInPolyTime (fun p : Carried × Rows =>
    if HornSAT.solve p.2 then some (p.1.2.2.filter (readTrail p.1.1
      (fun v => PolarityChange.assignment (fun x => p.1.2.1.contains (x,true)) (HornSAT.assignment p.2) v)))
    else none) (encPair Carry F) (encOption S) := by
  let src := fst Carry F
  let f := snd Carry F
  let yes := HornSAT.computableInPolyTime_solve.comp f
  let forced := HornSAT.computableInPolyTime_forced.comp f
  let pack := src.fst'.prod (src.snd'.fst'.prod (forced.prod src.snd'.snd'))
  exact yes.ite ((optionSome S).comp (marks_filter_poly.comp pack)) (const none)

attribute [local irreducible] binaryReady TwoSAT.solve Orientation.checks in
theorem from_oriented_poly : ComputableInPolyTime (fun p : (Clause' × Rows) × List Nat => fromOriented p.1 p.2)
    D (encOption S) := by
  let checked := encPair D F
  let frame := encPair D R
  let original := fst D R
  let signs := snd D R
  let carry := original.fst'.fst'.prod (signs.prod original.snd')
  let painted := paint_poly.comp (signs.prod original.fst'.snd')
  let lifted := finish_poly.comp (carry.prod painted)
  let gate := TwoSAT.computableInPolyTime_solve.comp (snd D F)
  let mask := TwoSAT.computableInPolyTime_chosenLiterals.comp (snd D F)
  let browse := gate.ite (lifted.comp ((fst D F).prod mask)) (const none)
  let checks := Orientation.checks_poly.comp (fst U S).snd'
  let short := BoundedElimination.close_binary_poly.comp (fst U S).snd'
  have machine := short.ite (const (none : Option (List Nat))) (browse.comp (id'.prod checks))
  exact machine.of_enc_eq (fun p => rfl)

attribute [local irreducible] unitRun fromOriented in
theorem recover_oriented_poly :
    ComputableInPolyTime (fun p : Rows × List Nat => recoverOriented p.1 p.2)
      (encPair F S) (encOption S) :=
  from_oriented_poly.comp ((unit_run_poly.comp (fst F S)).prod (snd F S))

attribute [local irreducible] query recoverOriented attemptCached in
theorem offer_from_poly :
    ComputableInPolyTime (fun p : (Rows × Catalog) × Nat => offerFrom p.1.1 p.1.2 p.2) (encPair Q N) O := by
  let inp := encPair Q N
  let ctx := encPair inp S
  let test : ((Rows × Catalog) × Nat) × List Nat → Entry → Bool := fun p e => p.2.contains e.1
  let cand := (fst inp S).fst'.snd'
  let keep := filterWithInput (test := test) cand (contains (fst ctx E).snd' (snd ctx E).fst')
  let prepared := recover_oriented_poly.comp ((id'.prod pivots_poly).comp Choice.query_poly)
  let call := attempt_cached_poly.comp ((fst inp S).fst'.fst'.prod keep)
  let emit : (Rows × Catalog) × Nat → List Nat → Option Rows :=
    fun p vs => attemptCached p.1.1 (chosen p.1.2 vs.contains)
  have runner := optionElimWithInput (body := emit) prepared (const none) call
  apply runner.of_enc_eq
  intro p
  cases h : recoverOriented (query p.1.1 p.1.2 p.2) (pivots (query p.1.1 p.1.2 p.2)) <;> simp [offerFrom,h,emit]

attribute [local irreducible] offerFrom selected in
private theorem offer_horn_poly :
    ComputableInPolyTime (fun p : Context × Nat => offerHorn p.1 p.2) (encPair X N) O := by
  let args := (fst X N).fst'.prod selected_poly
  exact offer_from_poly.comp (args.prod (snd X N))

attribute [local irreducible] offerHorn in
private theorem scan_horn_poly : ComputableInPolyTime scanHorn X O := by
  let keys := (map (fst N F)).comp (snd F (encPair K G)).fst'
  exact findSome_poly keys offer_horn_poly

attribute [local irreducible] prepare scanHorn in
theorem next_horn_poly : ComputableInPolyTime nextHorn F O :=
  scan_horn_poly.comp prepare_poly

attribute [local irreducible] BoundedElimination.next nextHorn Choice.nextChoiceOrPrior in
theorem next_horn_or_prior_poly : ComputableInPolyTime nextHornOrPrior F O := by
  let offered := (optionSome F).comp (snd F F)
  have groupMachine := optionElimWithInput (body := fun (_ : Rows) (g : Rows) => some g)
    next_horn_poly Choice.next_choice_or_prior_poly offered
  have preferred : ComputableInPolyTime (fun f => (nextHorn f).orElse fun _ => Choice.nextChoiceOrPrior f) F O := by
    apply groupMachine.of_enc_eq
    intro f
    cases nextHorn f <;> simp
  have machine := optionElimWithInput (body := fun (_ : Rows) (g : Rows) => some g)
    BoundedElimination.next_poly preferred offered
  apply machine.of_enc_eq
  intro f
  cases h : BoundedElimination.next f <;> simp [nextHornOrPrior,h]

attribute [local irreducible] nextHornOrPrior in
theorem horn_step_poly : ComputableInPolyTime hornStep F F :=
  optionGetDWithInput next_horn_or_prior_poly id'

private def boundedState (root : Rows) (_ : Nat) (state : Rows) : Prop :=
  state.length ≤ root.length ∧ state.vars ⊆ root.vars ∧ (state = root ∨ narrow state = true)

private theorem preserve_bound {root f : Rows} {k : Nat} (prev : boundedState root k f) :
    boundedState root (k + 1) (hornStep f) := by
  obtain ⟨count,names,shape⟩ := prev
  obtain ⟨_,short,sub,conforms⟩ := horn_step_invariants f
  refine ⟨short.trans count,fun _ used => names (sub used),?_⟩
  rcases conforms with same | thin
  · rw [same]
    exact shape
  · exact Or.inr thin

theorem horn_close_poly : ComputableInPolyTime hornClose F F :=
  (iterate_spec ((length_list N).comp pivots_poly) id' horn_step_poly boundedState
    (fun _ => ⟨le_rfl,fun _ h => h,Or.inl rfl⟩) (fun _ _ _ _ => preserve_bound)
    BoundedElimination.state_bound_poly (fun _ _ _ _ h => BoundedElimination.state_bits_bound h.1 h.2.1 h.2.2)).1

attribute [local irreducible] hornClose binaryReady in
theorem try_raw_poly (rankCap localCap : Nat) : ComputableInPolyTime (tryRaw rankCap localCap) F (encOption B) := by
  let binary := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp horn_close_poly)
  let fallback := (Reachable.tryCNF_poly rankCap localCap).comp horn_close_poly
  exact (BoundedElimination.close_binary_poly.comp horn_close_poly).ite binary fallback







#print axioms from_oriented_poly
#print axioms recover_oriented_poly
#print axioms offer_from_poly
#print axioms next_horn_poly
#print axioms next_horn_or_prior_poly
#print axioms horn_step_poly
#print axioms horn_close_poly
#print axioms try_raw_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented
