import ResidualAffineCoverSlackHullAgenda
import ResidualAffineDenialOrbitCollectiveCoverSolve

namespace CanonicalResidual.AffinePrivateDenialPair.SlackClosureExit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open PinSummary.ExteriorScope
open PhaseJoin.AffineClauseVolume (Satisfiable)
open AffineDenialHullFeedback (Agenda Denials Models Thin)
open AffinePreparedDenialTerminal (catalog catalog_eq covered demands demands_exact)
open AffineSharedElimination.Update (Book prepare encBook)

private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev D := encList G
private abbrev S := encPair C D
private abbrev Out := encOption encBool

set_option maxRecDepth 15000
set_option maxHeartbeats 1100000
attribute [local irreducible] ComputableInPolyTime

def cover (s : Agenda) : Option Bool := AffineDenialOrbit.Cells.CollectiveCover.finish (BranchHullExit.encode s)

theorem cover_exact {s : Agenda} {b : Bool} (hit : cover s = some b) :
    b = true ↔ ∃ a, Models s a :=
  (AffineDenialOrbit.Cells.CollectiveCover.finish_exact hit).trans (exists_congr (BranchHullExit.encode_exact s))

theorem cover_retains_partial {s : Agenda} {b : Bool}
    (prior : AffineDenialOrbit.Cells.CollectiveCover.partialFinish (BranchHullExit.encode s) = some b) :
    cover s = some b := AffineDenialOrbit.Cells.CollectiveCover.finish_retains_partial prior

theorem cover_retains_feedback {s : Agenda} {b : Bool}
    (prior : AffineDenialOrbit.Cells.CollectiveCover.feedbackFinish (BranchHullExit.encode s) = some b) :
    cover s = some b := AffineDenialOrbit.Cells.CollectiveCover.finish_retains_feedback prior

theorem cover_retains_affine {s : Agenda} {b : Bool}
    (prior : AffineDenialOrbit.Cells.CollectiveCover.affineFinish (BranchHullExit.encode s) = some b) :
    cover s = some b := AffineDenialOrbit.Cells.CollectiveCover.finish_retains_affine prior

theorem cover_retains_matrix {s : Agenda} {b : Bool}
    (prior : AffineDenialOrbit.Cells.CollectiveCover.matrixFinish (BranchHullExit.encode s) = some b) :
    cover s = some b := AffineDenialOrbit.Cells.CollectiveCover.finish_retains_matrix prior

theorem cover_retains_keyCover {s : Agenda} {b : Bool}
    (prior : AffineDenialOrbit.Cells.KeyCover.finish (BranchHullExit.encode s) = some b) :
    cover s = some b := AffineDenialOrbit.Cells.CollectiveCover.finish_retains prior

theorem cover_retains_reclassify {s : Agenda} {b : Bool}
    (prior : AffineDenialOrbit.Cells.PeriodQuotient.Reclassify.finish (BranchHullExit.encode s) = some b) :
    cover s = some b := cover_retains_keyCover (AffineDenialOrbit.Cells.KeyCover.finish_retains prior)

theorem cover_retains_period {s : Agenda} {b : Bool}
    (prior : AffineDenialOrbit.Cells.PeriodQuotient.finish (BranchHullExit.encode s) = some b) :
    cover s = some b := cover_retains_reclassify (AffineDenialOrbit.Cells.PeriodQuotient.Reclassify.finish_retains prior)

theorem cover_retains_conditional {s : Agenda} {b : Bool}
    (prior : AffineDenialOrbit.Cells.ConditionalOverlap.finish (BranchHullExit.encode s) = some b) :
    cover s = some b := cover_retains_period (AffineDenialOrbit.Cells.PeriodQuotient.finish_retains prior)

theorem cover_retains_ordered {s : Agenda} {b : Bool}
    (prior : AffineDenialOrbit.Cells.OrderedOverlap.finish (BranchHullExit.encode s) = some b) :
    cover s = some b := cover_retains_conditional (AffineDenialOrbit.Cells.ConditionalOverlap.finish_retains prior)

theorem cover_retains {s : Agenda} {b : Bool}
    (prior : AffineCoverSlackHull.Closure.run (BranchHullExit.encode s) = some b) :
    cover s = some b :=
  cover_retains_ordered (AffineDenialOrbit.Cells.OrderedOverlap.finish_retains
    (AffineDenialOrbit.Cells.TwoKernels.finish_retains
      (AffineDenialOrbit.Cells.finish_retains (AffineDenialOrbit.Aligned.afterClosure_retains prior))))

theorem cover_retains_batch {s : Agenda} {b : Bool}
    (prior : AffineDenialOrbit.Aligned.afterClosure (BranchHullExit.encode s) = some b) :
    cover s = some b :=
  cover_retains_ordered (AffineDenialOrbit.Cells.OrderedOverlap.finish_retains
    (AffineDenialOrbit.Cells.TwoKernels.finish_retains (AffineDenialOrbit.Cells.finish_retains prior)))

theorem cover_retains_cells {s : Agenda} {b : Bool}
    (prior : AffineDenialOrbit.Cells.finish (BranchHullExit.encode s) = some b) :
    cover s = some b :=
  cover_retains_ordered (AffineDenialOrbit.Cells.OrderedOverlap.finish_retains (AffineDenialOrbit.Cells.TwoKernels.finish_retains prior))

theorem cover_retains_two {s : Agenda} {b : Bool}
    (prior : AffineDenialOrbit.Cells.TwoKernels.finish (BranchHullExit.encode s) = some b) :
    cover s = some b := cover_retains_ordered (AffineDenialOrbit.Cells.OrderedOverlap.finish_retains prior)

def finish (s : Agenda) : Option Bool :=
  (SlackHullExit.finish s).orElse (fun _ => cover s)

theorem finish_exact {s : Agenda} (thin : Thin s.1) {b : Bool}
    (hit : finish s = some b) : b = true ↔ ∃ a, Models s a := by
  cases first : SlackHullExit.finish s with
  | none => exact cover_exact (by simpa only [finish,first,Option.orElse_none] using hit)
  | some u =>
    obtain rfl := Option.some.inj (by simpa only [finish,first,Option.orElse_some] using hit)
    exact SlackHullExit.finish_exact thin first

theorem finish_retains {s : Agenda} {b : Bool}
    (prior : SlackHullExit.finish s = some b) : finish s = some b := by
  simp only [finish,prior,Option.orElse_some]

def decide (ds : Denials) : Option Bool :=
  let closed := AffineDenialHullFeedback.close ds
  (AffineDenialHullFeedback.inspect closed).orElse (fun _ => finish closed)

theorem decide_exact {ds : Denials} {b : Bool} (hit : SlackClosureExit.decide ds = some b) :
    b = true ↔ ∃ a : Nat → Bool, ∀ d ∈ ds, ¬ d.Holds a := by
  let s := AffineDenialHullFeedback.close ds
  have same : (∃ a, Models s a) ↔ ∃ a : Nat → Bool, ∀ d ∈ ds, ¬ d.Holds a :=
    exists_congr (AffineDenialHullFeedback.close_exact ds)
  change (AffineDenialHullFeedback.inspect s).orElse (fun _ => finish s) = some b at hit
  cases direct : AffineDenialHullFeedback.inspect s with
  | none =>
    exact (finish_exact (AffineDenialHullFeedback.close_width ds)
      (by simpa only [direct,Option.orElse_none] using hit)).trans same
  | some v =>
    obtain rfl := Option.some.inj (by simpa only [direct,Option.orElse_some] using hit)
    exact (AffineDenialHullFeedback.inspect_exact (AffineDenialHullFeedback.close_width ds) direct).trans same

def solve (b : Book) (f : CNF Nat) : Option Bool :=
  let data := catalog b
  if covered data f then SlackClosureExit.decide (demands data f) else none

theorem solve_exact {F : XORSAT.System} (live : XORSAT.Satisfiable F)
    {f : CNF Nat} {b : Bool} (hit : solve (prepare F) f = some b) : b = true ↔ Satisfiable (F,f) := by
  unfold solve at hit
  rw [catalog_eq] at hit
  dsimp only at hit
  split at hit
  · rename_i covers
    refine (decide_exact hit).trans ?_
    constructor
    · rintro ⟨seed,accepted⟩
      have tapeLive : (SignedAffineStamps.certificate F).2 = true :=
        (SignedAffineStamps.analyze_live F).mpr live
      obtain ⟨model,valid,reads⟩ := SignedAffineStamps.seed_model F tapeLive
        (seed := (XORSAT.labels F).map seed) (List.length_map _)
      exact ⟨model,valid,(demands_exact reads covers).mp accepted⟩
    · rintro ⟨a,affine,ordinary⟩
      have reads : SeedBinary.Reads F a a :=
        fun _ hv => SignedAffineStamps.stamp_value F affine hv
      exact ⟨a,(demands_exact reads covers).mpr ordinary⟩
  · cases hit

private theorem orElse_poly {A : Type} {encA : A ↪ List Bool} {first second : A → Option Bool}
    (p : ComputableInPolyTime first encA Out) (q : ComputableInPolyTime second encA Out) :
    ComputableInPolyTime (fun a => (first a).orElse (fun _ => second a)) encA Out := by
  have run := optionElimWithInput (body := fun (_ : A) b => some b)
    p q ((optionSome encBool).comp (snd encA encBool))
  refine run.of_enc_eq ?_
  intro a
  cases first a <;> rfl

attribute [local irreducible] AffineDenialOrbit.Cells.CollectiveCover.finish BranchHullExit.encode in
theorem cover_poly : ComputableInPolyTime cover S Out := by
  unfold cover
  exact AffineDenialOrbit.Cells.CollectiveCover.finish_poly.comp BranchHullExit.encode_poly

attribute [local irreducible] cover SlackHullExit.finish in
theorem finish_poly : ComputableInPolyTime finish S Out := by
  unfold finish
  exact orElse_poly SlackHullExit.finish_poly cover_poly

private theorem inspect_poly : ComputableInPolyTime AffineDenialHullFeedback.inspect S Out := by
  let dead := (GuardImplicationTable.build_poly.comp (fst C D)).fst'
  let empty := (listIsEmpty' G).comp (snd C D)
  exact dead.ite (const (some false)) (empty.ite (const (some true)) (const none))

attribute [local irreducible] AffineDenialHullFeedback.inspect finish in
theorem decide_poly : ComputableInPolyTime SlackClosureExit.decide D Out := by
  unfold decide
  exact (orElse_poly inspect_poly finish_poly).comp AffineDenialHullFeedback.trace_poly.snd'

attribute [local irreducible] decide AffinePreparedDenialTerminal.catalog covered demands in
theorem solve_poly : ComputableInPolyTime (fun p : Book × CNF Nat => solve p.1 p.2)
    (encPair encBook C) Out := by
  unfold solve
  let data := (AffinePreparedDenialTerminal.catalog_poly.comp (fst encBook C)).prod (snd encBook C)
  let branch := AffinePreparedDenialTerminal.covered_poly.ite
    (decide_poly.comp AffinePreparedDenialTerminal.demands_poly) (const none)
  exact branch.comp data

#print axioms cover_exact
#print axioms cover_retains
#print axioms cover_retains_batch
#print axioms cover_retains_cells
#print axioms cover_retains_two
#print axioms cover_retains_ordered
#print axioms cover_retains_conditional
#print axioms cover_retains_period
#print axioms cover_retains_reclassify
#print axioms cover_retains_keyCover
#print axioms cover_retains_matrix
#print axioms cover_retains_affine
#print axioms cover_retains_partial
#print axioms cover_retains_feedback
#print axioms finish_exact
#print axioms finish_retains
#print axioms decide_exact
#print axioms solve_exact
#print axioms cover_poly
#print axioms finish_poly
#print axioms decide_poly
#print axioms solve_poly

end CanonicalResidual.AffinePrivateDenialPair.SlackClosureExit
