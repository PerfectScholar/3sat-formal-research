import ResidualAffinePrivateDenialElimination

namespace CanonicalResidual.AffinePrivateDenialPair

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open PhaseJoin.AffineClauseVolume (Satisfiable)
open AffineDenialHullFeedback (Agenda Denials Models Thin)
open AffinePreparedDenialTerminal (catalog catalog_eq covered demands demands_exact)
open AffineSharedElimination.Update (Book prepare)
open AffineRelativeBasis (holds_append)
open scoped List

set_option maxRecDepth 22500
set_option maxHeartbeats 5100000

def padded (ns : List Nat) (d : XORSAT.System) : XORSAT.System :=
  ns.map SeedBinary.visible ++ d

def standard (ns : List Nat) (d : XORSAT.System) : XORSAT.System :=
  AffineRows.normalize ns (Readout.board (padded ns d))

private theorem padded_exact (ns : List Nat) (d : XORSAT.System) (a : Nat → Bool) :
    (padded ns d).Holds a ↔ d.Holds a := by
  unfold padded
  rw [holds_append]
  refine ⟨And.right,fun model => ⟨?_,model⟩⟩
  intro e used
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
  change a v + (a v + 0) = false
  cases a v <;> rfl

private theorem padded_scope {ns : List Nat} {d : XORSAT.System}
    (inside : XORSAT.labels d ⊆ ns) : XORSAT.labels (padded ns d) ⊆ ns := by
  intro v used
  obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp used
  rcases List.mem_append.mp he with pad | old
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp pad
    have eq : v = u := by simpa [SeedBinary.visible] using hv
    exact eq.symm ▸ hu
  · exact inside (XORSAT.mem_labels.mpr ⟨e,old,hv⟩)

private theorem readout_scope (f : XORSAT.System) :
    XORSAT.labels (Readout.board f) ⊆ XORSAT.labels f := by
  intro v used
  obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp used
  by_cases live : XORSAT.Satisfiable f
  · rw [Readout.board_rows live] at he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    rcases List.mem_cons.mp hv with rfl | there
    · exact hu
    · exact (Readout.support_sublist ..).subset there
  · have off : (SignedAffineStamps.analyze f).1 ≠ true :=
      fun h => live ((SignedAffineStamps.analyze_live f).mp h)
    have eq : Readout.board f = [⟨[],true⟩] := by simp [Readout.board,off]
    rw [eq,List.mem_singleton] at he
    subst e
    exact (List.not_mem_nil hv).elim

theorem standard_exact {ns : List Nat} {d : XORSAT.System} (names : ns.Nodup)
    (inside : XORSAT.labels d ⊆ ns) (a : Nat → Bool) :
    (standard ns d).Holds a ↔ d.Holds a := by
  have normed : (standard ns d).Holds a ↔ (Readout.board (padded ns d)).Holds a := by
    unfold standard AffineRows.normalize
    rw [AffineRows.trim_eval]
    simp only [AffineSystem.Holds,List.forall_mem_map]
    exact forall_congr' fun e => forall_congr' fun used =>
      AffineRows.canonical_eval e names
        (fun _ he => padded_scope inside (readout_scope _ (XORSAT.mem_labels.mpr ⟨e,used,he⟩))) a
  exact normed.trans ((Readout.board_exact _ a).trans (padded_exact ns d a))

def names (ds : Denials) : List Nat := XORSAT.labels ds.flatten

def normalized (ds : Denials) : Denials := (ds.map (standard (names ds))).dedup

theorem normalized_exact (ds : Denials) (a : Nat → Bool) :
    (∀ d ∈ normalized ds, ¬ d.Holds a) ↔ (∀ d ∈ ds, ¬ d.Holds a) := by
  simp only [normalized,List.mem_dedup,List.forall_mem_map]
  refine forall_congr' fun d => forall_congr' fun used => ?_
  exact not_congr (standard_exact (XORSAT.nodup_labels _) (fun v hv => by
    obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp hv
    exact XORSAT.mem_labels.mpr ⟨e,List.mem_flatten.mpr ⟨d,used,he⟩,hv⟩) a)

theorem normalized_fits (ds : Denials) : Fits (names ds) (normalized ds) := by
  intro e used
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact AffineRows.normalize_board _ _

abbrev Frame := List Nat × List Nat
abbrev Work := Bool × Denials

def frame (s : Agenda) : Frame := (names s.2,s.1.distinctVars)

def choose (f : Frame) (ds : Denials) : Option Denials :=
  f.1.findSome? (offer f.1 f.2 ds)

def tick (f : Frame) (w : Work) : Work :=
  if w.1 then w else
    match choose f w.2 with
    | none => (true,w.2)
    | some next => (false,next)

def begin (s : Agenda) : Work := (false,normalized s.2)

def trace (s : Agenda) : Work := (tick (frame s))^[(begin s).2.length+1] (begin s)

def shrink (s : Agenda) : Denials := (trace s).2

theorem tick_fits {f : Frame} {w : Work} (fit : Fits f.1 w.2) : Fits f.1 (tick f w).2 := by
  unfold tick
  split
  · exact fit
  · split
    · exact fit
    · rename_i next chosen
      obtain ⟨v,_,found⟩ := List.exists_of_findSome?_eq_some chosen
      exact offer_fits fit found

theorem tick_mass (f : Frame) (w : Work) : mass (tick f w).2 ≤ mass w.2 := by
  unfold tick
  split
  · rfl
  · split
    · exact le_rfl
    · rename_i next chosen
      obtain ⟨v,_,found⟩ := List.exists_of_findSome?_eq_some chosen
      exact (offer_mass found).le

theorem tick_count (f : Frame) (w : Work) : (tick f w).2.length ≤ w.2.length := by
  unfold tick
  split
  · rfl
  · split
    · exact le_rfl
    · rename_i next chosen
      obtain ⟨v,_,found⟩ := List.exists_of_findSome?_eq_some chosen
      exact (offer_decreases found).le

theorem tick_progress {f : Frame} {w : Work} (moving : (tick f w).1 = false) :
    w.1 = false ∧ (tick f w).2.length < w.2.length := by
  by_cases old : w.1 = true
  · simp [tick, old] at moving
  · have prior : w.1 = false := Bool.eq_false_iff.mpr old
    simp only [tick,ite_eq_right old] at moving ⊢
    cases chosen : choose f w.2 with
    | none => simp [chosen] at moving
    | some next =>
      obtain ⟨v,_,found⟩ := List.exists_of_findSome?_eq_some chosen
      exact ⟨prior,offer_decreases found⟩

theorem tick_exact {f : Frame} {w : Work} {cnf : CNF Nat} (protect : ∀ v ∈ cnf.vars,v ∈ f.2)
    (unique : f.1.Nodup) (fit : Fits f.1 w.2) :
    (∃ a,Models (cnf,(tick f w).2) a) ↔ ∃ a,Models (cnf,w.2) a := by
  unfold tick
  split
  · rfl
  · split
    · rfl
    · rename_i next chosen
      obtain ⟨v,_,found⟩ := List.exists_of_findSome?_eq_some chosen
      exact offer_exact protect unique fit found

private theorem moving_count (f : Frame) (w : Work) (n : Nat) :
    ((tick f)^[n] w).1 = false → n + ((tick f)^[n] w).2.length ≤ w.2.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro on
    have ⟨prior,less⟩ := tick_progress on
    have budget := ih prior
    omega

theorem trace_stops (s : Agenda) : (trace s).1 = true := by
  by_contra! no
  have still : (trace s).1 = false := Bool.eq_false_iff.mpr no
  have count := moving_count (frame s) (begin s) ((begin s).2.length+1) still
  omega

private theorem stopped_fixed (f : Frame) (d : Denials) (n : Nat) :
    ((tick f)^[n] (false,d)).1 = true → choose f ((tick f)^[n] (false,d)).2 = none := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let curr := (tick f)^[n] (false,d)
    change (tick f curr).1 = true → choose f (tick f curr).2 = none
    intro done
    by_cases previous : curr.1 = true
    · have eq : tick f curr = curr := by simp [tick,previous]
      rw [eq]
      exact ih previous
    · have before : curr.1 = false := Bool.eq_false_iff.mpr previous
      cases followed : choose f curr.2
      · simp [tick,before,followed]
      · simp [tick,before,followed] at done

theorem shrink_fixed (s : Agenda) : choose (frame s) (shrink s) = none :=
  stopped_fixed (frame s) (normalized s.2) ((begin s).2.length+1) (trace_stops s)

theorem shrink_exact (s : Agenda) :
    (∃ a,Models (s.1,shrink s) a) ↔ ∃ a,Models s a := by
  have protect : ∀ x ∈ s.1.vars,x ∈ (frame s).2 :=
    fun _ hx => CNF.mem_distinctVars.mpr hx
  have unique : (frame s).1.Nodup := XORSAT.nodup_labels _
  have each (n : Nat) :
      Fits (frame s).1 ((tick (frame s))^[n] (begin s)).2 ∧
      ((∃ a,Models (s.1,((tick (frame s))^[n] (begin s)).2) a) ↔ ∃ a,Models s a) := by
    induction n with
    | zero =>
      refine ⟨normalized_fits _,exists_congr (fun a => ?_)⟩
      exact Iff.rfl.and (normalized_exact s.2 a)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨tick_fits ih.1,(tick_exact protect unique ih.1).trans ih.2⟩
  exact (each ((begin s).2.length+1)).2

def finish (s : Agenda) : Option Bool :=
  let reduced := AffineDenialHullFeedback.initial (shrink s)
  AffineDenialHullFeedback.inspect (s.1 ++ reduced.1,reduced.2)

theorem finish_exact {s : Agenda} (thin : Thin s.1) {b : Bool} (hit : finish s = some b) :
    b = true ↔ ∃ a,Models s a := by
  let reduced := AffineDenialHullFeedback.initial (shrink s)
  have width : Thin (s.1 ++ reduced.1) :=
    fun r seen => (List.mem_append.mp seen).elim (thin r) (AffineDenialHullFeedback.initial_width _ r)
  refine (AffineDenialHullFeedback.inspect_exact width hit).trans (Iff.trans ?_ (shrink_exact s))
  apply exists_congr
  intro a
  unfold Models
  simp only [CNF.eval_append,Bool.and_eq_true]
  have compiled := AffineDenialHullFeedback.initial_exact (shrink s) a
  exact and_assoc.trans (Iff.rfl.and compiled)

def decide (ds : Denials) : Option Bool :=
  let closed := AffineDenialHullFeedback.close ds
  (AffineDenialHullFeedback.inspect closed).orElse (fun _ => finish closed)

theorem decide_exact {ds : Denials} {b : Bool} (hit : decide ds = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ d ∈ ds, ¬ d.Holds a := by
  let s := AffineDenialHullFeedback.close ds
  have same : (∃ a, Models s a) ↔ ∃ a : Nat → Bool,∀ d ∈ ds, ¬ d.Holds a :=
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
  if covered data f then decide (demands data f) else none

theorem solve_exact {F : XORSAT.System} (live : XORSAT.Satisfiable F)
    {f : CNF Nat} {b : Bool} (hit : solve (prepare F) f = some b) :
    b = true ↔ Satisfiable (F,f) := by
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
      have reads : SeedBinary.Reads F a a := fun _ hv => SignedAffineStamps.stamp_value F affine hv
      exact ⟨a,(demands_exact reads covers).mpr ordinary⟩
  · cases hit

#print axioms standard_exact
#print axioms normalized_exact
#print axioms normalized_fits
#print axioms tick_fits
#print axioms tick_mass
#print axioms tick_count
#print axioms tick_progress
#print axioms tick_exact
#print axioms trace_stops
#print axioms shrink_fixed
#print axioms shrink_exact
#print axioms finish_exact
#print axioms decide_exact
#print axioms solve_exact

end CanonicalResidual.AffinePrivateDenialPair
