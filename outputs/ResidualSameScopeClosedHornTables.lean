import ResidualSameScopeBinaryClosureNative
import ResidualLocalPrimeProjectionContraction
import ResidualGuardedPrivateEnvelopeNative

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.ClosedHorn

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open PinSummary.ExteriorScope.GuardedPrivateEnvelope (pins_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open LocalClauseRepair.PrimeProjection (Entails Prime entails_mono)

set_option maxRecDepth 19500
set_option maxHeartbeats 2350000

def pins (t : Table) (w : List Bool) : Clause Nat := t.1.map fun v => (v,value t.1 w v)

def ask (oracle : Oracle) (t : Table) (w : List Bool) : Bool :=
  ProjectedPins.Shared.check oracle (pins t w)

def prune (oracle : Oracle) (t : Table) : Table := (t.1,t.2.filter (ask oracle t))

def sharedStep (ts : Tables) : Tables :=
  let oracle := build (scaffold ts)
  ts.map (prune oracle)

theorem ask_exact {b : CNF Nat} (width : Binary b) (t : Table) (w : List Bool) :
    ask (build b) t w = true ↔ probe b t w = true := by
  rw [ask,pins_exact width,probe_exact width]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  constructor
  · intro all v hv
    exact (all (v,value t.1 w v) (List.mem_map_of_mem hv)).symm
  · intro agree l used
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact (agree v hv).symm

theorem shared_step_exact (ts : Tables) : sharedStep ts = step ts := by
  unfold sharedStep step
  apply List.map_congr_left
  intro t _
  unfold prune tighten
  congr 1
  apply List.filter_congr
  intro w _
  exact Bool.eq_iff_iff.mpr (ask_exact (scaffold_width ts) t w)

abbrev State := Bool × Tables

def tick (s : State) : State :=
  if s.1 then s else let next := sharedStep s.2; (next == s.2,next)

def sharedClose (ts : Tables) : Tables := (tick^[tally ts] (false,ts)).2

private theorem tick_projection (s : State) (done : s.1 = true → sharedStep s.2 = s.2) :
    (tick s).2 = sharedStep s.2 ∧
      ((tick s).1 = true → sharedStep (tick s).2 = (tick s).2) := by
  obtain ⟨mark,ts⟩ := s
  cases mark
  · exact ⟨rfl,fun stop => congrArg sharedStep (beq_iff_eq.mp stop)⟩
  · have fixed := done rfl
    exact ⟨fixed.symm,fun _ => fixed⟩

private theorem tick_iterate (ts : Tables) (k : Nat) :
    (tick^[k] (false,ts)).2 = sharedStep^[k] ts ∧
      ((tick^[k] (false,ts)).1 = true → sharedStep (tick^[k] (false,ts)).2 = (tick^[k] (false,ts)).2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have next := tick_projection _ ih.2
    exact ⟨next.1.trans (congrArg sharedStep ih.1),next.2⟩

theorem shared_close_exact (ts : Tables) : sharedClose ts = close ts := by
  unfold sharedClose close
  rw [(tick_iterate ts (tally ts)).1,show sharedStep = step from funext shared_step_exact]

theorem tick_stops (ts : Tables) : tick (true,ts) = (true,ts) := rfl

def blocker (t : Table) (w : List Bool) : Clause Nat :=
  t.1.map fun v => (v,!(value t.1 w v))

def blockers (t : Table) : CNF Nat :=
  (words.filter fun w => !wordFits t w).map (blocker t)

theorem blocker_false (t : Table) (w : List Bool) (a : Nat → Bool) :
    (blocker t w).eval a = false ↔ Agrees t w a := by
  rw [Bool.eq_false_iff]
  constructor
  · intro no v used
    by_contra bad
    have opposite : a v = !(value t.1 w v) := by
      cases atA : a v <;> cases atW : value t.1 w v <;> simp_all
    exact no ((Clause.eval_eq_true_iff ..).mpr ⟨(v,!(value t.1 w v)),List.mem_map_of_mem used,opposite⟩)
  · intro agrees yes
    obtain ⟨l,used,on⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    change a v = !(value t.1 w v) at on
    rw [← agrees v hv] at on
    exact (show ∀ b : Bool,b ≠ !b from by decide) _ on

private theorem fits_transport {t : Table} {a b : Nat → Bool} (same : ∀ v ∈ t.1,a v = b v)
    (holds : Fits t a) : Fits t b := by
  obtain ⟨w,used,agree⟩ := holds
  exact ⟨w,used,fun v hv => (agree v hv).trans (same v hv)⟩

theorem blockers_exact {t : Table} (small : t.1.length ≤ 3) (a : Nat → Bool) :
    (blockers t).eval a = true ↔ Fits t a := by
  constructor
  · intro model
    obtain ⟨w,used,same⟩ := words_complete t.1 small a
    have fits : wordFits t w = true := by
      apply Bool.eq_true_of_not_eq_false
      intro miss
      have listed : blocker t w ∈ blockers t :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨used,by simp [miss]⟩)
      have yes := (CNF.eval_eq_true_iff ..).mp model _ listed
      exact Bool.false_ne_true (((blocker_false ..).mpr same).symm.trans yes)
    exact fits_transport same ((wordFits_exact ..).mp fits)
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨w,listed,rfl⟩ := List.mem_map.mp hr
    have miss := (List.mem_filter.mp listed).2
    apply Bool.eq_true_of_not_eq_false
    intro bad
    have same := (blocker_false ..).mp bad
    have valid := (wordFits_exact ..).mpr (fits_transport (fun v hv => (same v hv).symm) model)
    simp [valid] at miss

def lower (t : Table) (r : Clause Nat) : Clause Nat :=
  SameScopeTrim.sweep t 3 r.dedup r.dedup

def primeRows (t : Table) : CNF Nat := (blockers t).map (lower t)

theorem lower_sublist (t : Table) (r : Clause Nat) : (lower t r).Sublist r :=
  (sweep_sublist ..).trans (List.dedup_sublist _)

private theorem all_tests {t : Table} {r : Clause Nat} (hr : r ∈ blockers t) :
    r.length = t.1.length ∧ scope r ⊆ t.1 := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
  constructor
  · simp [blocker]
  · intro v found
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp found
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hl
    exact hn

private theorem consequence_exact {t : Table} {r : Clause Nat} (localSupport : scope r ⊆ t.1) :
    consequence t r = true ↔ Entails (Fits t) r := by
  constructor
  · intro check a fits
    obtain ⟨w,used,same⟩ := fits
    have out := List.all_eq_true.mp check w used
    exact (Clause.eval_congr (fun l hl => same l.1 (localSupport (List.mem_map_of_mem hl)))).symm.trans out
  · intro forced
    exact List.all_eq_true.mpr (fun w hw => forced _ ⟨w,hw,fun _ _ => rfl⟩)

theorem lowered_prime {t : Table} (small : t.1.length ≤ 3) {r : Clause Nat} (hr : r ∈ blockers t) :
    Prime (Fits t) (lower t r) := by
  have supports := (all_tests hr).2
  have seed : consequence t r.dedup = true :=
    (consequence_exact (fun _ h => supports (scope_subset (List.dedup_sublist r).subset h))).mpr
      (entails_mono (fun _ hl => List.mem_dedup.mpr hl)
        (fun a good => (CNF.eval_eq_true_iff ..).mp ((blockers_exact small a).mpr good) r hr))
  have low := lower_sublist t r
  refine ⟨(sweep_sublist ..).nodup (List.nodup_dedup _),
    (consequence_exact (fun _ h => supports (scope_subset low.subset h))).mp (sweep_valid _ _ _ _ seed),?_⟩
  intro c sub entailed l keep
  by_contra absent
  have examined := (sweep_sublist t 3 r.dedup r.dedup).subset keep
  have count := (List.dedup_sublist r).length_le.trans ((all_tests hr).1.symm ▸ small)
  have no := sweep_minimal t count examined keep
  have csub : c ⊆ drop (lower t r) l := fun k hk =>
    List.mem_filter.mpr ⟨sub hk,by
      have distinct : k ≠ l := fun eq => absent (eq ▸ hk)
      simp [distinct]⟩
  have sound : Entails (Fits t) (drop (lower t r) l) := entails_mono csub entailed
  have kept : scope (drop (lower t r) l) ⊆ t.1 :=
    fun _ h => supports (scope_subset low.subset (scope_subset List.filter_sublist.subset h))
  exact Bool.false_ne_true (no.symm.trans ((consequence_exact kept).mpr sound))

theorem prime_rows_exact {t : Table} (small : t.1.length ≤ 3) (a : Nat → Bool) :
    (primeRows t).eval a = true ↔ Fits t a := by
  constructor
  · intro yes
    apply (blockers_exact small a).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have lowerGood := (CNF.eval_eq_true_iff ..).mp yes _ (List.mem_map_of_mem hr)
    exact entails_mono (lower_sublist t r).subset (fun _ h => h) a lowerGood
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact (lowered_prime small hq).2.1 a model

def compile (ts : Tables) : CNF Nat := ts.flatMap primeRows

theorem compile_exact {ts : Tables} (small : Small ts) (a : Nat → Bool) :
    (compile ts).eval a = true ↔ Holds ts a := by
  simp only [compile,CNF.eval_eq_true_iff,List.forall_mem_flatMap,Holds]
  exact forall_congr' (fun t => imp_congr_right (fun used => by
    simpa only [CNF.eval_eq_true_iff] using prime_rows_exact (small t used) a))

#print axioms ask_exact
#print axioms shared_step_exact
#print axioms shared_close_exact
#print axioms tick_stops
#print axioms blockers_exact
#print axioms lowered_prime
#print axioms prime_rows_exact
#print axioms compile_exact

end CanonicalResidual.SameScopeTrim.BinaryClosure.ClosedHorn
