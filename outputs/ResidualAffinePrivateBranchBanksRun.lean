import ResidualAffinePrivateBranchBanksNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.AffinePrivateDenialPair.BranchBanks

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open PinSummary.ExteriorScope
open PhaseJoin.AffineClauseVolume (Satisfiable)
open AffineDenialHullFeedback (Agenda Denials Models Thin)
open AffinePreparedDenialTerminal (catalog catalog_eq covered demands demands_exact)
open AffineSharedElimination.Update (Book prepare encBook)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 4100000

private abbrev N := encNat
private abbrev C := encCNF
private abbrev Gs := encList XORSAT.encoding
private abbrev S := encPair C Gs
private abbrev Out := encOption encBool
private abbrev Query := encPair S N

def side (s : Agenda) (banks : Banks) (b : Bool) : Option Bool :=
  AffinePrivateDenialPair.finish (s.1,arm banks b)

def combine (lo hi : Option Bool) : Option Bool :=
  if lo == some true || hi == some true then some true
  else if lo == some false && hi == some false then some false
  else none

def attempt (s : Agenda) (v : Nat) : Option Bool :=
  if s.1.distinctVars.contains v then none
  else
    let banks := project v s.2
    combine (side s banks false) (side s banks true)

private theorem combine_exact {P Q : Prop} {lo hi : Option Bool} {ans : Bool}
    (left : ∀ b, lo = some b → (b = true ↔ P))
    (right : ∀ b, hi = some b → (b = true ↔ Q))
    (given : combine lo hi = some ans) : ans = true ↔ P ∨ Q := by
  rcases lo with _ | (_ | _) <;> rcases hi with _ | (_ | _) <;>
    simp_all [combine]

private theorem split_models {s : Agenda} {v : Nat} (free : v ∉ s.1.vars) :
    ((∃ a,Models (s.1,arm (project v s.2) false) a) ∨
      (∃ a,Models (s.1,arm (project v s.2) true) a)) ↔ ∃ a,Models s a := by
  rw [← project_models free s.2,← exists_or]
  apply exists_congr
  intro a
  have helpers (b : Bool) : Models (s.1,arm (project v s.2) b) a ↔
      s.1.eval a = true ∧ ¬ blocked s.2 (Function.update a v b) := by
    have view : Models (s.1,arm (project v s.2) b) a ↔
        s.1.eval a = true ∧ ¬ blocked (arm (project v s.2) b) a := by
      simp only [Models,blocked,not_exists,not_and]
    exact view.trans (Iff.rfl.and (not_congr (arm_exact v s.2 a b)))
  rw [helpers false,helpers true,project_lifts,Bool.exists_bool]
  tauto

theorem attempt_exact {s : Agenda} {v : Nat} (thin : Thin s.1) {b : Bool}
    (got : attempt s v = some b) : b = true ↔ ∃ a,Models s a := by
  unfold attempt at got
  split at got
  · contradiction
  · rename_i disabled
    have free : v ∉ s.1.vars := fun h => disabled (List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr h))
    let banks := project v s.2
    have answer (c t : Bool) (h : side s banks c = some t) :
        t = true ↔ ∃ a, Models (s.1,arm banks c) a :=
      AffinePrivateDenialPair.finish_exact (s := (s.1,arm banks c)) thin h
    exact (combine_exact (answer false) (answer true) got).trans (split_models free)

def scan (s : Agenda) : Option Bool := (names s.2).findSome? (attempt s)

theorem scan_exact {s : Agenda} (thin : Thin s.1) {b : Bool}
    (hit : scan s = some b) : b = true ↔ ∃ a,Models s a := by
  obtain ⟨_,_,found⟩ := List.exists_of_findSome?_eq_some hit
  exact attempt_exact thin found

def finish (s : Agenda) : Option Bool := (AffinePrivateDenialPair.finish s).orElse (fun _ => scan s)

theorem finish_retains {s : Agenda} {b : Bool} (prior : AffinePrivateDenialPair.finish s = some b) :
    finish s = some b := by simp [finish,prior]

theorem finish_exact {s : Agenda} (thin : Thin s.1) {b : Bool}
    (hit : finish s = some b) : b = true ↔ ∃ a,Models s a := by
  cases prior : AffinePrivateDenialPair.finish s with
  | none => exact scan_exact thin (by simpa [finish,prior] using hit)
  | some answer =>
    have same : answer = b := Option.some.inj (by simpa [finish,prior] using hit)
    exact same ▸ AffinePrivateDenialPair.finish_exact thin prior

def decide (ds : Denials) : Option Bool :=
  let closed := AffineDenialHullFeedback.close ds
  (AffineDenialHullFeedback.inspect closed).orElse (fun _ => finish closed)

theorem decide_exact {ds : Denials} {b : Bool} (hit : BranchBanks.decide ds = some b) :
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
  if covered data f then BranchBanks.decide (demands data f) else none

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

private theorem combine_poly :
    ComputableInPolyTime (fun p : Option Bool × Option Bool => combine p.1 p.2)
      (encPair Out Out) Out := by
  let lo := fst Out Out
  let hi := snd Out Out
  let yes := const (encIn := encPair Out Out) (encOut := Out) (some true)
  let no := const (encIn := encPair Out Out) (encOut := Out) (some false)
  have anyTrue := bool_or' (beq lo yes) (beq hi yes)
  have bothFalse := bool_and' (beq lo no) (beq hi no)
  exact anyTrue.ite (const (some true)) (bothFalse.ite (const (some false)) (const none))

theorem attempt_poly :
    ComputableInPolyTime (fun p : Agenda × Nat => attempt p.1 p.2) Query Out := by
  let s := fst S N
  let v := snd S N
  let fixed := (CNF.computableInPolyTime_distinctVars N).comp s.fst'
  let banks := project_poly.comp (s.snd'.prod v)
  let lo := AffinePrivateDenialPair.finish_poly.comp (s.fst'.prod ((arm_poly false).comp banks))
  let hi := AffinePrivateDenialPair.finish_poly.comp (s.fst'.prod ((arm_poly true).comp banks))
  exact (contains fixed v).ite (const none) (combine_poly.comp (lo.prod hi))

theorem scan_poly : ComputableInPolyTime scan S Out :=
  findSome_poly (offer := attempt) (AffineRows.labels_poly.comp
    ((flatten (encAffineEquation N)).comp (snd C Gs))) attempt_poly

private theorem orElse_poly {A : Type} {encA : A ↪ List Bool} {first second : A → Option Bool}
    (p : ComputableInPolyTime first encA Out) (q : ComputableInPolyTime second encA Out) :
    ComputableInPolyTime (fun a => (first a).orElse (fun _ => second a)) encA Out := by
  have run := optionElimWithInput (body := fun (_ : A) b => some b)
    p q ((optionSome encBool).comp (snd encA encBool))
  refine run.of_enc_eq ?_
  intro a
  cases first a <;> rfl

theorem finish_poly : ComputableInPolyTime finish S Out :=
  orElse_poly AffinePrivateDenialPair.finish_poly scan_poly

private theorem inspect_poly : ComputableInPolyTime AffineDenialHullFeedback.inspect S Out := by
  let dead := (GuardImplicationTable.build_poly.comp (fst C Gs)).fst'
  let empty := (listIsEmpty' XORSAT.encoding).comp (snd C Gs)
  exact dead.ite (const (some false)) (empty.ite (const (some true)) (const none))

theorem decide_poly : ComputableInPolyTime BranchBanks.decide Gs Out :=
  (orElse_poly inspect_poly finish_poly).comp AffineDenialHullFeedback.trace_poly.snd'

theorem solve_poly : ComputableInPolyTime (fun p : Book × CNF Nat => solve p.1 p.2)
    (encPair encBook C) Out := by
  let data := (AffinePreparedDenialTerminal.catalog_poly.comp (fst encBook C)).prod (snd encBook C)
  let branch := AffinePreparedDenialTerminal.covered_poly.ite
    (decide_poly.comp AffinePreparedDenialTerminal.demands_poly) (const none)
  exact branch.comp data

#print axioms attempt_exact
#print axioms scan_exact
#print axioms finish_retains
#print axioms finish_exact
#print axioms decide_exact
#print axioms solve_exact
#print axioms attempt_poly
#print axioms scan_poly
#print axioms finish_poly
#print axioms decide_poly
#print axioms solve_poly

end CanonicalResidual.AffinePrivateDenialPair.BranchBanks
