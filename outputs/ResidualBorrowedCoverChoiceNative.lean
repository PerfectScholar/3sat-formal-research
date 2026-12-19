import ResidualBorrowedCoverChoiceSolver
import ResidualBorrowedCoverChoiceUnitNative
import ResidualBorrowedCoverGraphNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 2500000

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
private abbrev P := encPair K R

attribute [local irreducible] coveredBy in
private theorem providers_poly :
    ComputableInPolyTime (fun p : Catalog × Clause' => providers p.1 p.2) P K := by
  let args := encPair P E
  let test : (Catalog × Clause') → Entry → Bool := fun p e => e.2.any (coveredBy p.2)
  let check : ((Catalog × Clause') × Entry) → Clause' → Bool := fun p s => coveredBy p.1.2 s
  let row := (fst args R).fst'.snd'
  let pick := anyWithInput (test := check) (snd P E).snd'
    (CoverGraph.covered_by_poly.comp (row.prod (snd args R)))
  exact filterWithInput (test := test) (fst K R) pick

attribute [local irreducible] providers in
private theorem demand_row_poly :
    ComputableInPolyTime (fun p : Catalog × (Nat × Clause') => demandRow p.1 p.2.1 p.2.2)
      (encPair K (encPair N R)) R := by
  let rest := snd K (encPair N R)
  let args := (fst K (encPair N R)).prod rest.snd'
  let head := rest.fst'.prod (const (encOut := B) false)
  have emit : ComputableInPolyTime (fun e : Entry => (e.1,true)) E L :=
    (fst N F).prod (const (encOut := B) true)
  exact cons' head ((map emit).comp (providers_poly.comp args))

attribute [local irreducible] demandRow thinRow in
private theorem demands_for_poly :
    ComputableInPolyTime (fun p : Catalog × Entry => demandsFor p.1 p.2) (encPair K E) F := by
  let inp := encPair K E
  let args := fst inp R
  let rows := (filter (bool_not.comp CoverGraph.thin_row_poly)).comp (snd K E).snd'
  let emit : (Catalog × Entry) → Clause' → Clause' := fun p r => demandRow p.1 p.2.1 r
  let fields := args.fst'.prod (args.snd'.fst'.prod (snd inp R))
  exact mapWithInput (f := emit) rows (demand_row_poly.comp fields)

private theorem demands_poly : ComputableInPolyTime demands K F :=
  flatMapWithInput (f := demandsFor) id' demands_for_poly

private theorem incompatible_poly : ComputableInPolyTime (fun p : Rows × (Nat × Nat) =>
    incompatible p.1 p.2.1 p.2.2) (encPair F (encPair N N)) B := by
  let pair := snd F (encPair N N)
  exact bool_and' (bool_not.comp (beq pair.fst' pair.snd')) (bool_not.comp Separated.separated_poly)

attribute [local irreducible] incompatible pivots in
theorem denials_poly : ComputableInPolyTime denials F F := by
  let frame := encPair F S
  let owner := encPair frame N
  let args := encPair owner N
  let test : (Rows × List Nat) × Nat → Nat → Bool := fun p y => incompatible p.1.1 p.2 y
  let each := fst owner N
  let low := each.snd'
  let high := snd owner N
  let matchPair := each.fst'.fst'.prod (low.prod high)
  let subset := filterWithInput (test := test) (fst frame N).snd' (incompatible_poly.comp matchPair)
  let row : (Rows × List Nat) × Nat → Nat → Clause' := fun p y => [(p.2,false),(y,false)]
  let first := low.prod (const (encOut := B) false)
  let second := high.prod (const (encOut := B) false)
  have encRow : ComputableInPolyTime (fun p : ((Rows × List Nat) × Nat) × Nat => row p.1 p.2)
      args R := cons' first (cons' second (const []))
  let emit : (Rows × List Nat) → Nat → Rows :=
    fun p x => (p.2.filter (incompatible p.1 x)).map fun y => [(x,false),(y,false)]
  have body : ComputableInPolyTime (fun p : (Rows × List Nat) × Nat => emit p.1 p.2) owner F :=
    mapWithInput (f := row) subset encRow
  exact (flatMapWithInput (f := emit) (snd F S) body).comp (id'.prod pivots_poly)

attribute [local irreducible] demands denials in
theorem board_poly : ComputableInPolyTime (fun p : Rows × Catalog => board p.1 p.2) Q F :=
  listAppend' (demands_poly.comp (snd F K)) (denials_poly.comp (fst F K))

private theorem pin_poly : ComputableInPolyTime (fun p : Rows × Nat => pin p.1 p.2) (encPair F N) F :=
  cons' (cons' ((snd F N).prod (const (encOut := B) true)) (const [])) (fst F N)

attribute [local irreducible] board pin in
theorem query_poly :
    ComputableInPolyTime (fun p : (Rows × Catalog) × Nat => query p.1.1 p.1.2 p.2) (encPair Q N) F :=
  pin_poly.comp ((board_poly.comp (fst Q N)).prod (snd Q N))

attribute [local irreducible] query recover attemptCached in
theorem offer_from_poly :
    ComputableInPolyTime (fun p : (Rows × Catalog) × Nat => offerFrom p.1.1 p.1.2 p.2) (encPair Q N) O := by
  let inp := encPair Q N
  let ctx := encPair inp S
  let test : ((Rows × Catalog) × Nat) × List Nat → Entry → Bool := fun p e => p.2.contains e.1
  let cand := (fst inp S).fst'.snd'
  let keep := filterWithInput (test := test) cand (contains (fst ctx E).snd' (snd ctx E).fst')
  let prepared := recover_poly.comp ((id'.prod pivots_poly).comp query_poly)
  let call := attempt_cached_poly.comp ((fst inp S).fst'.fst'.prod keep)
  let emit : (Rows × Catalog) × Nat → List Nat → Option Rows :=
    fun p vs => attemptCached p.1.1 (chosen p.1.2 vs.contains)
  have runner := optionElimWithInput (body := emit) prepared (const none) call
  apply runner.of_enc_eq
  intro p
  cases h : recover (query p.1.1 p.1.2 p.2) (pivots (query p.1.1 p.1.2 p.2)) <;> simp [offerFrom,h,emit]

attribute [local irreducible] offerFrom selected in
private theorem offer_choice_poly :
    ComputableInPolyTime (fun p : Context × Nat => offerChoice p.1 p.2) (encPair X N) O := by
  let args := (fst X N).fst'.prod selected_poly
  exact offer_from_poly.comp (args.prod (snd X N))

attribute [local irreducible] offerChoice in
private theorem scan_choices_poly : ComputableInPolyTime scanChoices X O := by
  let keys := (map (fst N F)).comp (snd F (encPair K G)).fst'
  exact findSome_poly keys offer_choice_poly

attribute [local irreducible] prepare scanChoices in
theorem next_choice_poly : ComputableInPolyTime nextChoice F O :=
  scan_choices_poly.comp prepare_poly

attribute [local irreducible] BoundedElimination.next nextChoice CoverGraph.nextLinkedOrPrior in
theorem next_choice_or_prior_poly : ComputableInPolyTime nextChoiceOrPrior F O := by
  let offered := (optionSome F).comp (snd F F)
  have groupMachine := optionElimWithInput (body := fun (_ : Rows) (g : Rows) => some g)
    next_choice_poly CoverGraph.next_linked_or_prior_poly offered
  have preferred : ComputableInPolyTime (fun f => (nextChoice f).orElse fun _ => CoverGraph.nextLinkedOrPrior f) F O := by
    apply groupMachine.of_enc_eq
    intro f
    cases nextChoice f <;> simp
  have machine := optionElimWithInput (body := fun (_ : Rows) (g : Rows) => some g)
    BoundedElimination.next_poly preferred offered
  apply machine.of_enc_eq
  intro f
  cases h : BoundedElimination.next f <;> simp [nextChoiceOrPrior,h]

attribute [local irreducible] nextChoiceOrPrior in
theorem choice_step_poly : ComputableInPolyTime choiceStep F F :=
  optionGetDWithInput next_choice_or_prior_poly id'

private def boundedState (root : Rows) (_ : Nat) (state : Rows) : Prop :=
  state.length ≤ root.length ∧ state.vars ⊆ root.vars ∧ (state = root ∨ narrow state = true)

private theorem preserve_bound {root f : Rows} {k : Nat} (prev : boundedState root k f) :
    boundedState root (k + 1) (choiceStep f) := by
  obtain ⟨count,names,shape⟩ := prev
  obtain ⟨_,short,sub,conforms⟩ := choice_step_invariants f
  refine ⟨short.trans count,fun _ used => names (sub used),?_⟩
  rcases conforms with same | thin
  · rw [same]
    exact shape
  · exact Or.inr thin

theorem choice_close_poly : ComputableInPolyTime choiceClose F F :=
  (iterate_spec ((length_list N).comp pivots_poly) id' choice_step_poly boundedState
    (fun _ => ⟨le_rfl,fun _ h => h,Or.inl rfl⟩) (fun _ _ _ _ => preserve_bound)
    BoundedElimination.state_bound_poly (fun _ _ _ _ h => BoundedElimination.state_bits_bound h.1 h.2.1 h.2.2)).1

attribute [local irreducible] choiceClose binaryReady in
theorem try_raw_poly (rankCap localCap : Nat) : ComputableInPolyTime (tryRaw rankCap localCap) F (encOption B) := by
  let binary := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp choice_close_poly)
  let fallback := (Reachable.tryCNF_poly rankCap localCap).comp choice_close_poly
  exact (BoundedElimination.close_binary_poly.comp choice_close_poly).ite binary fallback






#print axioms denials_poly
#print axioms board_poly
#print axioms offer_from_poly
#print axioms next_choice_poly
#print axioms next_choice_or_prior_poly
#print axioms choice_step_poly
#print axioms choice_close_poly
#print axioms try_raw_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice
