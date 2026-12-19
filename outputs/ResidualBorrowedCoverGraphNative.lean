import ResidualBorrowedCoverGraphSolver
import ResidualBorrowedIndependentBlockNative
import ResidualScopeGuardImplicationTableNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph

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
private abbrev BB := encPair E E
private abbrev RR := encPair R R

private theorem tag_poly : ComputableInPolyTime tag N L :=
  id'.prod (const false)

theorem catalog_poly : ComputableInPolyTime catalog F K :=
  mapWithInput (f := fun (f : Rows) v => (v,localProjection f v)) pivots_poly
    ((snd F N).prod Blocks.local_projection_poly)

theorem thin_row_poly : ComputableInPolyTime thinRow R B :=
  unary_le' (length_list L) (const 3)

attribute [local irreducible] thinRow in
theorem covered_by_poly :
    ComputableInPolyTime (fun p : Clause' × Clause' => coveredBy p.1 p.2) RR B := by
  let test : (Clause' × Clause') → Literal Nat → Bool := fun p l => p.1.any (· == l)
  let more := encPair RR L
  have found : ComputableInPolyTime (fun p : (Clause' × Clause') × Literal Nat => test p.1 p.2) more B :=
    anyWithInput (test := fun p l => l == p.2) (fst RR L).fst' (beq (snd more L) (fst more L).snd')
  let subset := allWithInput (test := test) (snd R R) found
  exact bool_and' (thin_row_poly.comp (snd R R)) subset

attribute [local irreducible] thinRow coveredBy in
theorem lends_poly : ComputableInPolyTime (fun p : Entry × Entry => lends p.1 p.2) BB B := by
  let middle := encPair BB R
  let test : (Entry × Entry) → Clause' → Bool := fun p r => !thinRow r && p.2.2.any (coveredBy r)
  let fit : ((Entry × Entry) × Clause') → Clause' → Bool := fun p s => coveredBy p.2 s
  let later := (fst BB R).snd'.snd'
  let rows := (fst middle R).snd'.prod (snd middle R)
  let cover := anyWithInput (test := fit) later (covered_by_poly.comp rows)
  exact anyWithInput (test := test) (fst E E).snd'
    (bool_and' (bool_not.comp (thin_row_poly.comp (snd BB R))) cover)

attribute [local irreducible] lends separated in
private theorem link_poly :
    ComputableInPolyTime (fun p : Rows × (Entry × Entry) => link p.1 p.2.1 p.2.2)
      (encPair F BB) B := by
  let entries := snd F BB
  let x := entries.fst'.fst'
  let y := entries.snd'.fst'
  let apart := Separated.separated_poly.comp ((fst F BB).prod (x.prod y))
  let diff := bool_not.comp (beq x y)
  exact bool_and' (bool_and' diff apart) (lends_poly.comp entries)

attribute [local irreducible] link tag in
private theorem neighbors_poly :
    ComputableInPolyTime (fun p : (Rows × Catalog) × Entry => neighbors p.1.1 p.1.2 p.2)
      (encPair (encPair F K) E) R := by
  let frame := encPair F K
  let inp := encPair frame E
  let test : ((Rows × Catalog) × Entry) → Entry → Bool := fun p y => link p.1.1 p.2 y
  let scope := fst inp E
  let args := scope.fst'.fst'.prod (scope.snd'.prod (snd inp E))
  let subset := filterWithInput (test := test) (fst frame E).snd' (link_poly.comp args)
  exact (map (tag_poly.comp (fst N F))).comp subset

attribute [local irreducible] tag neighbors in
theorem make_graph_poly :
    ComputableInPolyTime (fun p : Rows × Catalog => makeGraph p.1 p.2) (encPair F K) G := by
  let frame := encPair F K
  let names := (map (tag_poly.comp (fst N F))).comp (snd F K)
  let emit : (Rows × Catalog) → Entry → Literal Nat × Clause' :=
    fun p e => (tag e.1,neighbors p.1 p.2 e)
  let target := tag_poly.comp (snd frame E).fst'
  let edges := mapWithInput (f := emit) (snd F K) (target.prod neighbors_poly)
  exact names.prod edges

attribute [local irreducible] catalog makeGraph in
theorem prepare_poly : ComputableInPolyTime prepare F X := by
  have emit : ComputableInPolyTime (fun p : Rows × Catalog => (p.1,p.2,makeGraph p.1 p.2))
      (encPair F K) X :=
    (fst F K).prod ((snd F K).prod make_graph_poly)
  exact emit.comp (id'.prod catalog_poly)

attribute [local irreducible] tag GuardImplicationTable.reachable in
theorem selected_poly :
    ComputableInPolyTime (fun p : Context × Nat => selected p.1 p.2) (encPair X N) K := by
  let pack := encPair K R
  let ctx := fst X N
  let reach := GuardImplicationTable.reachable_poly.comp (ctx.snd'.snd'.prod (tag_poly.comp (snd X N)))
  let test : Catalog × Clause' → Entry → Bool := fun p e => p.2.contains (tag e.1)
  let name := tag_poly.comp (snd pack E).fst'
  let keep := filterWithInput (test := test) (fst K R) (contains (fst pack E).snd' name)
  exact keep.comp (ctx.snd'.fst'.prod reach)

attribute [local irreducible] tidy outside in
theorem cached_candidate_poly :
    ComputableInPolyTime (fun p : Rows × Catalog => cachedCandidate p.1 p.2) (encPair F K) F := by
  let vs := (map (fst N F)).comp (snd F K)
  let base := Blocks.outside_poly.comp ((fst F K).prod vs)
  let emit : (Rows × Catalog) → Entry → Rows := fun _ e => e.2
  let parts := flatMapWithInput (f := emit) (snd F K) (snd (encPair F K) E).snd'
  exact tidy_poly.comp (listAppend' base parts)

attribute [local irreducible] eligibleBlock in
private theorem accepts_poly :
    ComputableInPolyTime (fun p : Rows × Catalog => accepts p.1 p.2) (encPair F K) B := by
  let vs := (map (fst N F)).comp (snd F K)
  let enough := unary_le' (const 3) ((length_list E).comp (snd F K))
  let eligible := Blocks.eligible_block_poly.comp ((fst F K).prod vs)
  exact bool_and' enough eligible

attribute [local irreducible] accepts cachedCandidate narrow in
theorem attempt_cached_poly :
    ComputableInPolyTime (fun p : Rows × Catalog => attemptCached p.1 p.2) (encPair F K) O := by
  let before := (length_list R).comp (fst F F)
  let after := (length_list R).comp (snd F F)
  let fits := bool_and' (narrow_poly.comp (snd F F)) (unary_le' after before)
  let finish := fits.ite ((optionSome F).comp (snd F F)) (const none)
  let args := (fst F K).prod cached_candidate_poly
  exact accepts_poly.ite (finish.comp args) (const none)

attribute [local irreducible] selected attemptCached in
private theorem offer_poly :
    ComputableInPolyTime (fun p : Context × Nat => offer p.1 p.2) (encPair X N) O :=
  attempt_cached_poly.comp ((fst X N).fst'.prod selected_poly)

attribute [local irreducible] offer in
private theorem scan_poly : ComputableInPolyTime scan X O := by
  let keys := (map (fst N F)).comp (snd F (encPair K G)).fst'
  exact findSome_poly keys offer_poly

attribute [local irreducible] scan prepare in
theorem next_linked_poly : ComputableInPolyTime nextLinked F O := scan_poly.comp prepare_poly

attribute [local irreducible] BoundedElimination.next nextLinked Blocks.nextBatchOrPrior in
theorem next_linked_or_prior_poly : ComputableInPolyTime nextLinkedOrPrior F O := by
  let offered := (optionSome F).comp (snd F F)
  have groupMachine := optionElimWithInput (body := fun (_ : Rows) (g : Rows) => some g)
    next_linked_poly Blocks.next_batch_or_prior_poly offered
  have preferred : ComputableInPolyTime (fun f => (nextLinked f).orElse fun _ => Blocks.nextBatchOrPrior f) F O := by
    apply groupMachine.of_enc_eq
    intro f
    cases nextLinked f <;> simp
  have machine := optionElimWithInput (body := fun (_ : Rows) (g : Rows) => some g)
    BoundedElimination.next_poly preferred offered
  apply machine.of_enc_eq
  intro f
  cases h : BoundedElimination.next f <;> simp [nextLinkedOrPrior,h]

attribute [local irreducible] nextLinkedOrPrior in
theorem linked_step_poly : ComputableInPolyTime linkedStep F F :=
  optionGetDWithInput next_linked_or_prior_poly id'

private def boundedState (root : Rows) (_ : Nat) (state : Rows) : Prop :=
  state.length ≤ root.length ∧ state.vars ⊆ root.vars ∧ (state = root ∨ narrow state = true)

private theorem preserve_bound {root f : Rows} {k : Nat} (prev : boundedState root k f) :
    boundedState root (k + 1) (linkedStep f) := by
  obtain ⟨count,names,shape⟩ := prev
  obtain ⟨_,short,sub,conforms⟩ := linked_step_invariants f
  refine ⟨short.trans count,fun _ used => names (sub used),?_⟩
  rcases conforms with same | thin
  · rw [same]
    exact shape
  · exact Or.inr thin

theorem linked_close_poly : ComputableInPolyTime linkedClose F F :=
  (iterate_spec ((length_list N).comp pivots_poly) id' linked_step_poly boundedState
    (fun _ => ⟨le_rfl,fun _ h => h,Or.inl rfl⟩) (fun _ _ _ _ => preserve_bound)
    BoundedElimination.state_bound_poly (fun _ _ _ _ h => BoundedElimination.state_bits_bound h.1 h.2.1 h.2.2)).1

attribute [local irreducible] linkedClose binaryReady in
theorem try_raw_poly (rankCap localCap : Nat) : ComputableInPolyTime (tryRaw rankCap localCap) F (encOption B) := by
  let binary := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp linked_close_poly)
  let fallback := (Reachable.tryCNF_poly rankCap localCap).comp linked_close_poly
  exact (BoundedElimination.close_binary_poly.comp linked_close_poly).ite binary fallback





#print axioms catalog_poly
#print axioms lends_poly
#print axioms make_graph_poly
#print axioms prepare_poly
#print axioms selected_poly
#print axioms cached_candidate_poly
#print axioms attempt_cached_poly
#print axioms next_linked_poly
#print axioms next_linked_or_prior_poly
#print axioms linked_step_poly
#print axioms linked_close_poly
#print axioms try_raw_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph
