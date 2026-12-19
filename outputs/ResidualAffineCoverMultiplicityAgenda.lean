import ResidualAffineCoverPhaseBudgetAgenda
import ResidualAffineCoverMultiplicityNative

namespace CanonicalResidual.AffinePrivateDenialPair.MultiplicityExit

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

def cover (s : Agenda) : Option Bool := AffineCoverMultiplicity.run (BranchHullExit.encode s)

theorem cover_exact {s : Agenda} {b : Bool} (hit : cover s = some b) :
    b = true ↔ ∃ a, Models s a :=
  (AffineCoverMultiplicity.run_exact hit).trans (exists_congr (BranchHullExit.encode_exact s))

def finish (s : Agenda) : Option Bool :=
  (PhaseBudgetExit.cover s).orElse (fun _ => (cover s).orElse (fun _ => TwoParentExit.finish s))

theorem finish_exact {s : Agenda} (thin : Thin s.1) {b : Bool}
    (hit : finish s = some b) : b = true ↔ ∃ a, Models s a := by
  cases first : PhaseBudgetExit.cover s with
  | none =>
    cases second : cover s with
    | none =>
      exact TwoParentExit.finish_exact thin
        (by simpa only [finish,first,second,Option.orElse_none] using hit)
    | some u =>
      obtain rfl := Option.some.inj (by simpa only [finish,first,second,Option.orElse_none,Option.orElse_some] using hit)
      exact cover_exact second
  | some u =>
    obtain rfl := Option.some.inj (by simpa only [finish,first,Option.orElse_some] using hit)
    exact PhaseBudgetExit.cover_exact first

theorem finish_retains {s : Agenda} (thin : Thin s.1) {b : Bool}
    (prior : PhaseBudgetExit.finish s = some b) : finish s = some b := by
  cases first : PhaseBudgetExit.cover s with
  | none =>
    cases second : cover s with
    | none => simpa only [finish,PhaseBudgetExit.finish,first,second,Option.orElse_none] using prior
    | some u =>
      have eq : u = b := Bool.eq_iff_iff.mpr ((cover_exact second).trans (PhaseBudgetExit.finish_exact thin prior).symm)
      simp only [finish,first,second,Option.orElse_none,Option.orElse_some,eq]
  | some u => simpa only [finish,PhaseBudgetExit.finish,first,Option.orElse_some] using prior

def decide (ds : Denials) : Option Bool :=
  let closed := AffineDenialHullFeedback.close ds
  (AffineDenialHullFeedback.inspect closed).orElse (fun _ => finish closed)

theorem decide_exact {ds : Denials} {b : Bool} (hit : MultiplicityExit.decide ds = some b) :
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
  if covered data f then MultiplicityExit.decide (demands data f) else none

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

attribute [local irreducible] AffineCoverMultiplicity.run BranchHullExit.encode in
theorem cover_poly : ComputableInPolyTime cover S Out := by
  unfold cover
  exact AffineCoverMultiplicity.run_poly.comp BranchHullExit.encode_poly

attribute [local irreducible] cover PhaseBudgetExit.cover TwoParentExit.finish in
theorem finish_poly : ComputableInPolyTime finish S Out := by
  unfold finish
  exact orElse_poly PhaseBudgetExit.cover_poly (orElse_poly cover_poly TwoParentExit.finish_poly)

private theorem inspect_poly : ComputableInPolyTime AffineDenialHullFeedback.inspect S Out := by
  let dead := (GuardImplicationTable.build_poly.comp (fst C D)).fst'
  let empty := (listIsEmpty' G).comp (snd C D)
  exact dead.ite (const (some false)) (empty.ite (const (some true)) (const none))

attribute [local irreducible] AffineDenialHullFeedback.inspect finish in
theorem decide_poly : ComputableInPolyTime MultiplicityExit.decide D Out := by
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
#print axioms finish_exact
#print axioms finish_retains
#print axioms decide_exact
#print axioms solve_exact
#print axioms cover_poly
#print axioms finish_poly
#print axioms decide_poly
#print axioms solve_poly

end CanonicalResidual.AffinePrivateDenialPair.MultiplicityExit
