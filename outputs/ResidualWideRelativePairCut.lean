import ResidualWideRelativeArticulationNative
import ResidualBinaryTorsoTwoCutNative
import ResidualContextGroundSeparatorPairNative

/-! Freeze a two-name support cut before reading any of its four phases. -/
namespace CanonicalResidual.WideRelativeCompletion.PairCut

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open AffineAbsorption (State)
open SameScopeTrim (Names)
open Entry.Exterior (Batch Ready Model collect collect_spec)
open CanonicalResidual.WideRelativeCompletion.Components (Layout scaffold)
open Articulation.Disjoin (either either_true either_false either_poly)
open TwoTerminal (bits bits_complete)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor (assignment_fixes)

namespace Cut
export CanonicalResidual.BinaryTorsoPath.TwoCut (Pins Bits regions regions_poly)
end Cut

namespace Ordered
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair
  (orderedPairs ordered_mem ordered_pairs_poly ordered_size)
end Ordered

abbrev Proposal := Cut.Pins × List Names

def catalogueFor (f : CNF Nat) : List Proposal :=
  let before := (Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.regions f).length
  ((Ordered.orderedPairs f.distinctVars).map fun p => (p,Cut.regions (f,p))).filter
    (fun q => decide (before < q.2.length))

def catalogue (batch : Batch) : List Proposal := catalogueFor (scaffold batch)

def literals (p : Cut.Pins) (b : Cut.Bits) : Clause Nat := [(p.1,b.1),(p.2,b.2)]

def phase (batch : Batch) (p : Cut.Pins) (b : Cut.Bits) : Batch :=
  SharedPivot.Condition.restrict batch (literals p b)

def inPhase (rankCap : Nat) (batch : Batch) (q : Proposal) (b : Cut.Bits) : Option Bool :=
  Components.solveWith rankCap (phase batch q.1 b) ([] :: q.2)

def tryPlan (rankCap : Nat) (batch : Batch) (q : Proposal) : Option Bool :=
  either (bits.map (inPhase rankCap batch q))

def scan (rankCap : Nat) (batch : Batch) : Option Bool :=
  (catalogue batch).findSome? (tryPlan rankCap batch)

def decide (rankCap : Nat) (batch : Batch) : Option Bool :=
  (Articulation.scan rankCap batch).orElse fun _ =>
    (scan rankCap batch).orElse fun _ => Components.decide rankCap batch

def attempt (rankCap phaseCap : Nat) (s : State) : Option Bool :=
  (collect rankCap phaseCap s).bind (decide rankCap)

set_option maxHeartbeats 1450000

theorem catalogue_exact {batch : Batch} {q : Proposal} :
    q ∈ catalogue batch ↔
      q.1 ∈ Ordered.orderedPairs (scaffold batch).distinctVars ∧
      q.2 = Cut.regions (scaffold batch,q.1) ∧
      (Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.regions
        (scaffold batch)).length < q.2.length := by
  simp only [catalogue,catalogueFor,List.mem_filter,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p,seen,rfl⟩,more⟩
    exact ⟨seen,rfl,more⟩
  · rintro ⟨seen,eq,more⟩
    exact ⟨⟨q.1,seen,Prod.ext rfl eq.symm⟩,more⟩

theorem catalogue_count (batch : Batch) :
    (catalogue batch).length ≤ (scaffold batch).numVars ^ 2 := by
  unfold catalogue catalogueFor
  refine (List.length_filter_le ..).trans ?_
  rw [List.length_map,← CNF.length_distinctVars]
  simpa only [Nat.pow_two] using Ordered.ordered_size (scaffold batch).distinctVars

theorem areas_pair (f : CNF Nat) (p : Cut.Pins) :
    SharedCutLayout.areas f [p.1,p.2] = Cut.regions (f,p) := by
  unfold SharedCutLayout.areas Cut.regions SharedCutLayout.query BinaryTorsoPath.TwoCut.hidden
  congr 1
  simp only [Prod.mk.injEq,true_and]
  apply List.filter_congr
  intro v _
  apply Bool.eq_iff_iff.mpr
  simp [Bool.and_eq_true]

theorem phase_layout (batch : Batch) (p : Cut.Pins) (b : Cut.Bits) :
    Layout (phase batch p b) ([] :: Cut.regions (scaffold batch,p)) := by
  simpa only [phase,literals,List.map_cons,List.map_nil,areas_pair] using
    SharedCutLayout.layout_restrict batch (literals p b)

theorem phase_safe {p : Cut.Pins} (distinct : p.1 ≠ p.2) (b : Cut.Bits) :
    SemanticSupport.FloodClosure.collision (literals p b) = false := by
  rcases p with ⟨v,w⟩
  rcases b with ⟨x,y⟩
  cases x <;> cases y <;> simp [SemanticSupport.FloodClosure.collision,literals,distinct,Ne.symm distinct]

theorem phase_ready {batch : Batch} {p : Cut.Pins} (ready : Ready batch)
    (distinct : p.1 ≠ p.2) (b : Cut.Bits) : Ready (phase batch p b) :=
  SharedPivot.Condition.restrict_ready ready (phase_safe distinct b)

theorem phase_exact {batch : Batch} {p : Cut.Pins} (ready : Ready batch)
    (distinct : p.1 ≠ p.2) (b : Cut.Bits) :
    (∃ a,Model (phase batch p b) a) ↔ ∃ a,Model batch a ∧ a p.1 = b.1 ∧ a p.2 = b.2 := by
  let lift (a : Nat → Bool) := CNF.applyAssignList (literals p b) a
  have first (a : Nat → Bool) : lift a p.1 = b.1 := by
    simp [lift,literals,CNF.applyAssignList]
  have second (a : Nat → Bool) : lift a p.2 = b.2 := by
    simp [lift,literals,CNF.applyAssignList,Function.update_of_ne (Ne.symm distinct)]
  have relation := SharedPivot.Condition.restrict_model ready (phase_safe distinct b)
  constructor
  · rintro ⟨a,local_⟩
    exact ⟨lift a,(relation a).mp local_,first a,second a⟩
  · rintro ⟨a,model,hx,hy⟩
    have same : lift a = a := assignment_fixes _ _ (fun _ hl => by
      rcases List.mem_pair.mp hl with rfl | rfl
      · exact hx
      · exact hy)
    refine ⟨a,(relation a).mpr ?_⟩
    change Model batch (lift a)
    rwa [same]

theorem in_phase_exact {batch : Batch} {rankCap : Nat} {q : Proposal} {b : Cut.Bits} {out : Bool}
    (ready : Ready batch) (listed : q ∈ catalogue batch) (hit : inPhase rankCap batch q b = some out) :
    out = true ↔ ∃ a,Model batch a ∧ a q.1.1 = b.1 ∧ a q.1.2 = b.2 := by
  have both := catalogue_exact.mp listed
  have distinct := Nat.ne_of_lt (Ordered.ordered_mem.mp both.1).2.2
  have layout : Layout (phase batch q.1 b) ([] :: q.2) :=
    both.2.1.symm ▸ phase_layout batch q.1 b
  exact (Components.solve_with_exact layout (phase_ready ready distinct b) hit).trans
    (phase_exact ready distinct b)

theorem try_plan_exact {batch : Batch} {rankCap : Nat} {q : Proposal} {b : Bool}
    (ready : Ready batch) (listed : q ∈ catalogue batch) (hit : tryPlan rankCap batch q = some b) :
    b = true ↔ ∃ a,Model batch a := by
  cases b
  · have no := (either_false _).mp hit
    refine iff_of_false (by decide) ?_
    rintro ⟨a,model⟩
    have tried := List.mem_map_of_mem (f := inPhase rankCap batch q) (bits_complete (a q.1.1) (a q.1.2))
    exact Bool.false_ne_true ((in_phase_exact ready listed (no _ tried)).mpr ⟨a,model,rfl,rfl⟩)
  · obtain ⟨cell,_,yes⟩ := List.mem_map.mp ((either_true _).mp hit)
    obtain ⟨a,model,_,_⟩ := (in_phase_exact (b := cell) ready listed yes).mp rfl
    exact iff_of_true rfl ⟨a,model⟩

theorem scan_exact {batch : Batch} {rankCap : Nat} {b : Bool}
    (ready : Ready batch) (hit : scan rankCap batch = some b) : b = true ↔ ∃ a,Model batch a := by
  obtain ⟨q,seen,reply⟩ := List.exists_of_findSome?_eq_some hit
  exact try_plan_exact ready seen reply

theorem decide_exact {batch : Batch} {rankCap : Nat} {b : Bool}
    (ready : Ready batch) (hit : decide rankCap batch = some b) : b = true ↔ ∃ a,Model batch a := by
  cases first : Articulation.scan rankCap batch with
  | some r =>
    have eq : r = b := by simpa only [decide,first,Option.orElse_some,Option.some.injEq] using hit
    subst r
    exact Articulation.scan_exact ready first
  | none =>
    cases next : scan rankCap batch with
    | some r =>
      have eq : r = b := by simpa only [decide,first,next,Option.orElse_none,Option.orElse_some,
        Option.some.injEq] using hit
      subst r
      exact scan_exact ready next
    | none =>
      exact Components.decide_exact ready (by simpa only [decide,first,next,Option.orElse_none] using hit)

theorem decide_preserves {batch : Batch} {rankCap : Nat} {b : Bool}
    (ready : Ready batch) (before : Articulation.decide rankCap batch = some b) :
    decide rankCap batch = some b := by
  cases reply : decide rankCap batch with
  | some next =>
    exact congrArg some (Bool.eq_iff_iff.mpr
      ((decide_exact ready reply).trans (Articulation.decide_exact ready before).symm))
  | none =>
    cases one : Articulation.scan rankCap batch <;> cases two : scan rankCap batch <;>
      simp only [decide,one,two,Option.orElse_none,Option.orElse_some,reduceCtorEq] at reply
    have solved : Components.decide rankCap batch = some b := by
      simpa only [Articulation.decide,one,Option.orElse_none] using before
    rw [solved] at reply
    contradiction

theorem attempt_exact {rankCap phaseCap : Nat} {s : State} {b : Bool}
    (hit : attempt rankCap phaseCap s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨batch,seen,result⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ready,models⟩ := collect_spec seen
  exact (decide_exact ready result).trans models

theorem preserves {rankCap phaseCap : Nat} {s : State} {b : Bool}
    (before : Articulation.attempt rankCap phaseCap s = some b) :
    attempt rankCap phaseCap s = some b := by
  obtain ⟨batch,seen,result⟩ := Option.bind_eq_some_iff.mp before
  exact Option.bind_eq_some_iff.mpr ⟨batch,seen,decide_preserves (collect_spec seen).1 result⟩

end CanonicalResidual.WideRelativeCompletion.PairCut
