import ResidualWideRelativeComponentsNative
import ResidualBinaryTorsoArticulationNative
import ResidualWideRelativeSharedCutLayout

/-! Reuse one support partition in both phases of a cut of the observed batch. -/
namespace CanonicalResidual.WideRelativeCompletion.Articulation

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open AffineAbsorption (State)
open SameScopeTrim (Names)
open Entry.Exterior (Batch Report Model Ready collect collect_spec)
open CanonicalResidual.WideRelativeCompletion.Components (Layout piece placed placed_exact scaffold)

namespace Cut
export CanonicalResidual.BinaryTorsoPath.Articulation
  (regions regions_poly regions_cover regions_agree region_closed)
end Cut

namespace Disjoin
export CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator
  (either either_true either_false either_poly)
end Disjoin

abbrev Proposal := Nat × List Names

def catalogueFor (f : CNF Nat) : List Proposal :=
  let before := (CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.regions f).length
  (f.distinctVars.map fun v => (v,Cut.regions (f,v))).filter (fun p => decide (before < p.2.length))

def catalogue (batch : Batch) : List Proposal := catalogueFor (scaffold batch)

def inPhase (rankCap : Nat) (batch : Batch) (p : Proposal) (bit : Bool) : Option Bool :=
  Components.solveWith rankCap (SharedPivot.phase batch p.1 bit) ([] :: p.2)

def tryPlan (rankCap : Nat) (batch : Batch) (p : Proposal) : Option Bool :=
  Disjoin.either [inPhase rankCap batch p false,inPhase rankCap batch p true]

def scan (rankCap : Nat) (batch : Batch) : Option Bool :=
  (catalogue batch).findSome? (tryPlan rankCap batch)

def decide (rankCap : Nat) (batch : Batch) : Option Bool :=
  (scan rankCap batch).orElse fun _ => Components.decide rankCap batch

def attempt (rankCap phaseCap : Nat) (s : State) : Option Bool :=
  (collect rankCap phaseCap s).bind (decide rankCap)

set_option maxHeartbeats 1450000

theorem catalogue_exact {batch : Batch} {p : Proposal} :
    p ∈ catalogue batch ↔ p.1 ∈ (scaffold batch).distinctVars ∧
      p.2 = Cut.regions (scaffold batch,p.1) ∧
      (CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.regions
        (scaffold batch)).length < p.2.length := by
  simp only [catalogue,catalogueFor,List.mem_filter,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v,seen,rfl⟩,more⟩
    exact ⟨seen,rfl,more⟩
  · rintro ⟨seen,eq,more⟩
    exact ⟨⟨p.1,seen,Prod.ext rfl eq.symm⟩,more⟩

theorem catalogue_count (batch : Batch) :
    (catalogue batch).length ≤ (scaffold batch).numVars := by
  unfold catalogue catalogueFor
  exact (List.length_filter_le ..).trans (by rw [List.length_map,CNF.length_distinctVars])

theorem phase_layout {batch : Batch} (ready : Ready batch) (v : Nat) (bit : Bool) :
    Layout (SharedPivot.phase batch v bit) ([] :: Cut.regions (scaffold batch,v)) := by
  rw [SharedPivot.phase_to_restriction ready]
  simpa only [List.map_cons,List.map_nil,SharedCutLayout.areas_single] using
    SharedCutLayout.layout_restrict batch [(v,bit)]

theorem in_phase_exact {batch : Batch} {rankCap : Nat} {p : Proposal} {bit b : Bool}
    (ready : Ready batch) (parts : p.2 = Cut.regions (scaffold batch,p.1))
    (hit : inPhase rankCap batch p bit = some b) :
    b = true ↔ ∃ a,Model batch a ∧ a p.1 = bit := by
  have layout : Layout (SharedPivot.phase batch p.1 bit) ([] :: p.2) :=
    parts.symm ▸ phase_layout ready p.1 bit
  exact (Components.solve_with_exact layout (SharedPivot.phase_ready ready ..) hit).trans
    (SharedPivot.phase_exact ready ..)

theorem try_plan_exact {batch : Batch} {rankCap : Nat} {p : Proposal} {b : Bool}
    (ready : Ready batch) (listed : p ∈ catalogue batch) (hit : tryPlan rankCap batch p = some b) :
    b = true ↔ ∃ a,Model batch a := by
  have parts := (catalogue_exact.mp listed).2.1
  cases b
  · have no := (Disjoin.either_false _).mp hit
    have fails (bit : Bool) : inPhase rankCap batch p bit = some false := by
      cases bit
      · exact no _ List.mem_cons_self
      · exact no _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine iff_of_false (by decide) ?_
    rintro ⟨a,model⟩
    exact Bool.false_ne_true ((in_phase_exact ready parts (fails (a p.1))).mpr ⟨a,model,rfl⟩)
  · have yes := (Disjoin.either_true _).mp hit
    rcases List.mem_cons.mp yes with low | high
    · obtain ⟨a,model,_⟩ := (in_phase_exact ready parts low.symm).mp rfl
      exact iff_of_true rfl ⟨a,model⟩
    · obtain ⟨a,model,_⟩ := (in_phase_exact ready parts (List.mem_singleton.mp high).symm).mp rfl
      exact iff_of_true rfl ⟨a,model⟩

theorem scan_exact {batch : Batch} {rankCap : Nat} {b : Bool}
    (ready : Ready batch) (hit : scan rankCap batch = some b) : b = true ↔ ∃ a,Model batch a := by
  obtain ⟨p,used,found⟩ := List.exists_of_findSome?_eq_some hit
  exact try_plan_exact ready used found

theorem decide_exact {batch : Batch} {rankCap : Nat} {b : Bool}
    (ready : Ready batch) (hit : decide rankCap batch = some b) : b = true ↔ ∃ a,Model batch a := by
  cases h : scan rankCap batch with
  | none => exact Components.decide_exact ready (by simpa only [decide,h,Option.orElse_none] using hit)
  | some r =>
    have eq : r = b := by simpa only [decide,h,Option.orElse_some,Option.some.injEq] using hit
    subst r
    exact scan_exact ready h

theorem decide_preserves {batch : Batch} {rankCap : Nat} {b : Bool}
    (ready : Ready batch) (before : Components.decide rankCap batch = some b) :
    decide rankCap batch = some b := by
  cases h : scan rankCap batch with
  | none => simpa only [decide,h,Option.orElse_none] using before
  | some r =>
    have eq := Bool.eq_iff_iff.mpr ((scan_exact ready h).trans (Components.decide_exact ready before).symm)
    simp only [decide,h,Option.orElse_some,eq]

theorem attempt_exact {rankCap phaseCap : Nat} {s : State} {b : Bool}
    (hit : attempt rankCap phaseCap s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨batch,observed,result⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ready,models⟩ := collect_spec observed
  exact (decide_exact ready result).trans models

theorem preserves {rankCap phaseCap : Nat} {s : State} {b : Bool}
    (before : Components.attempt rankCap phaseCap s = some b) :
    attempt rankCap phaseCap s = some b := by
  obtain ⟨batch,observed,result⟩ := Option.bind_eq_some_iff.mp before
  exact Option.bind_eq_some_iff.mpr ⟨batch,observed,decide_preserves (collect_spec observed).1 result⟩

end CanonicalResidual.WideRelativeCompletion.Articulation
