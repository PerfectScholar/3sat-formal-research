import ResidualNAEQuadraticDominance
import ResidualNAEQuadraticAlternatingStorage

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Dominance

open Cslib.Logic.PL
open Budget (OptionFeasible rank rounds mass edgeMass)
open Iteration (Feasible fuel live_hit live_nodup)
open Alternating (potential)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (lookup)

set_option maxHeartbeats 1800000

private theorem short_offer {near : List Coupling} (nonempty : near ≠ []) (short : near.length ≤ 2) :
    ∃ r ∈ near, edgeMass near ≤ 2*r.2.natAbs := by
  obtain _ | ⟨r,_ | ⟨q,_ | ⟨z,zs⟩⟩⟩ := near
  · exact (nonempty rfl).elim
  · exact ⟨r,List.mem_cons_self,by simp [edgeMass]; omega⟩
  · by_cases first : q.2.natAbs ≤ r.2.natAbs
    · exact ⟨r,List.mem_cons_self,by simp [edgeMass]; omega⟩
    · exact ⟨q,by simp,by simp [edgeMass]; omega⟩
  · simp at short

theorem small_findAt {es : List Coupling} {v : Nat} (nonempty : incident v es ≠ [])
    (short : (incident v es).length ≤ 2) : (findAt es v).isSome = true := by
  cases h : findAt es v with
  | some r => rfl
  | none =>
    obtain ⟨r,member,limit⟩ := short_offer nonempty short
    have miss : (incident v es).find? (fun q => decide (edgeMass (incident v es) ≤ 2*q.2.natAbs)) =
        none := h
    exact ((List.find?_eq_none.mp miss r member) (decide_eq_true limit)).elim

theorem no_small_at_fixed {es : List Coupling} (no : pick es = none) {v : Nat}
    (live : v ∈ liveNames es) (nonempty : incident v es ≠ []) : 2 < (incident v es).length := by
  by_contra! short
  have available := small_findAt nonempty short
  have absent := List.findSome?_eq_none_iff.mp no v live
  cases read : findAt es v <;> simp [read] at available absent

private theorem eliminate_names {e : Energy} {v : Nat} {r : Coupling}
    (used : r ∈ e.2) (near : touches v r = true) :
    ∀ w ∈ liveNames (eliminate e (v,r)).2, w ∈ liveNames e.2 ∧ w ≠ v := by
  have lookup_keeps (x : Nat) (hx : x ∈ liveNames e.2) :
      (lookup (substitution (v,r)) x).1 ∈ liveNames e.2 ∧
        (lookup (substitution (v,r)) x).1 ≠ v := by
    by_cases eq : x = v
    · subst x
      simpa [substitution,lookup] using (And.intro (other_live (v := v) used) (other_ne near))
    · simpa [substitution,lookup,eq,Ne.symm eq] using (And.intro hx eq)
  intro w hw
  obtain ⟨q,hq,pos⟩ := Budget.live_transport hw
  rcases pos with rfl | rfl
  · exact lookup_keeps q.1.1 (live_hit.mpr ⟨q,hq,Or.inl rfl⟩)
  · exact lookup_keeps q.1.2 (live_hit.mpr ⟨q,hq,Or.inr rfl⟩)

theorem tick_resources (e : Energy) :
    (tick e).2.length ≤ e.2.length ∧ mass (tick e) ≤ mass e ∧
      liveNames (tick e).2 ⊆ liveNames e.2 := by
  cases selected : pick e.2 with
  | none => simp [tick,selected]
  | some c =>
    obtain ⟨v,r⟩ := c
    obtain ⟨_,used,near,_⟩ := pick_sound selected
    simp only [tick,selected,Option.map_some,Option.getD_some]
    exact ⟨Budget.transport_count ..,Budget.transport_mass ..,fun w hw => (eliminate_names used near w hw).1⟩

theorem tick_strict {e : Energy} {c : Choice} (h : pick e.2 = some c) : fuel (tick e) < fuel e := by
  obtain ⟨v,r⟩ := c
  obtain ⟨live,used,near,_⟩ := pick_sound h
  have proper : (liveNames (eliminate e (v,r)).2).toFinset ⊂ (liveNames e.2).toFinset := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun w hw => List.mem_toFinset.mpr (eliminate_names used near w (List.mem_toFinset.mp hw)).1,?_⟩
    intro eq
    have old : v ∈ (liveNames e.2).toFinset := List.mem_toFinset.mpr live
    rw [← eq] at old
    exact (eliminate_names used near v (List.mem_toFinset.mp old)).2 rfl
  have short := Finset.card_lt_card proper
  simpa only [tick,h,Option.map_some,Option.getD_some,fuel,List.toFinset_card_of_nodup (live_nodup _)] using short

def pass (s : Option Energy) : Option Energy := Alternating.pass (s.map tick)

def close (e : Energy) : Option Energy := pass^[rounds e] (some (Budget.normalize e))

theorem pass_exact (s : Option Energy) : OptionFeasible (pass s) ↔ OptionFeasible s := by
  have prep : OptionFeasible (s.map tick) ↔ OptionFeasible s := by
    cases s with
    | none => rfl
    | some e => exact tick_exact e
  exact (Alternating.pass_exact (s.map tick)).trans prep

theorem close_exact (e : Energy) : OptionFeasible (close e) ↔ Feasible e := by
  have exactN (s : Option Energy) (n : Nat) : OptionFeasible (pass^[n] s) ↔ OptionFeasible s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',pass_exact,ih]
  exact (exactN ..).trans (Budget.normalize_feasible e)

theorem pass_progress (s : Option Energy) : pass s = s ∨ rank (pass s) < rank s := by
  cases s with
  | none => exact Or.inl rfl
  | some e =>
    cases p : pick e.2 with
    | none => simpa only [pass,Option.map_some,tick,p,Option.map_none,Option.getD_none] using
        Alternating.pass_progress (some e)
    | some c =>
      have smaller := Nat.add_lt_add_right (tick_strict p) 1
      have step : rank (Alternating.pass (some (tick e))) ≤ rank (some (tick e)) := by
        rcases Alternating.pass_progress (some (tick e)) with eq | descent
        · rw [eq]
        · exact descent.le
      exact Or.inr (step.trans_lt smaller)

private theorem bounded_fixed (s : Option Energy) (n : Nat) (h : rank s ≤ n) :
    pass (pass^[n] s) = pass^[n] s := by
  induction n generalizing s with
  | zero =>
    rcases pass_progress s with stable | short
    · exact stable
    · omega
  | succ n ih =>
    rcases pass_progress s with stable | short
    · simpa only [Function.iterate_fixed stable] using stable
    · rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem close_joint {e r : Energy} (h : close e = some r) :
    pick r.2 = none ∧ Budget.step r = some r ∧ Iteration.advance r = none := by
  have fit : rank (some (Budget.normalize e)) ≤ rounds e :=
    Nat.add_le_add_right (Alternating.fuel_le (Budget.normalize_names e)) 1
  have stable : pass (close e) = close e := bounded_fixed _ _ fit
  rw [h] at stable
  cases choice : pick r.2 with
  | none =>
    have same : Alternating.pass (some r) = some r := by
      simpa only [pass,Option.map_some,tick,choice,Option.map_none,Option.getD_none] using stable
    exact ⟨rfl,(Alternating.pass_fixed_iff r).mp same⟩
  | some c =>
    have sh := tick_strict choice
    have bad : Alternating.pass (some (tick r)) = some r := stable
    have rank_le : rank (Alternating.pass (some (tick r))) ≤ rank (some (tick r)) := by
      rcases Alternating.pass_progress (some (tick r)) with same | smaller
      · rw [same]
      · exact smaller.le
    rw [bad] at rank_le
    change fuel r + 1 ≤ fuel (tick r) + 1 at rank_le
    omega

theorem pass_resources {a b : Energy} (h : pass (some a) = some b) :
    potential b ≤ potential a ∧ mass b ≤ 256*mass a ∧ liveNames b.2 ⊆ liveNames a.2 := by
  obtain ⟨n,m,ids⟩ := tick_resources a
  obtain ⟨rows,weights,names⟩ := Alternating.pass_resources h
  have rank_le := Alternating.fuel_le ids
  refine ⟨rows.trans ?_,weights.trans (Nat.mul_le_mul_left _ m),fun x hx => ids (names hx)⟩
  unfold potential
  omega

theorem reachable_resources (e : Energy) (i : Nat) {r : Energy}
    (h : pass^[i] (some (Budget.normalize e)) = some r) :
    potential r ≤ potential e ∧ mass r ≤ 256^i * mass e ∧ liveNames r.2 ⊆ liveNames e.2 := by
  induction i generalizing r with
  | zero =>
    change some (Budget.normalize e) = some r at h
    rw [← Option.some.inj h]
    have ids := Budget.normalize_names e
    have rows : (Budget.normalize e).2.length ≤ e.2.length := Budget.transport_count ..
    have mag : mass (Budget.normalize e) ≤ mass e := Budget.transport_mass [] e
    have rank_le := Alternating.fuel_le ids
    refine ⟨?_,by simpa only [pow_zero,one_mul] using mag,ids⟩
    unfold potential
    omega
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at h
    cases eq : pass^[i] (some (Budget.normalize e)) with
    | none => simp [eq,pass,Alternating.pass] at h
    | some q =>
      obtain ⟨p,m,n⟩ := ih eq
      have after : pass (some q) = some r := by rwa [eq] at h
      obtain ⟨np,nm,nn⟩ := pass_resources after
      refine ⟨np.trans p,?_,fun _ hv => n (nn hv)⟩
      exact nm.trans ((Nat.mul_le_mul_left _ m).trans_eq (by rw [pow_succ']; ac_rfl))

def run (e : Energy) : Option Bool := Alternating.finish (close e)

def solve (f : CNF Nat) : Option Bool := (compile f).bind run

theorem run_exact {e : Energy} {ans : Bool} (h : run e = some ans) : ans = true ↔ Feasible e :=
  (Alternating.finish_exact h).trans (close_exact e)

theorem solve_exact {f : CNF Nat} {ans : Bool} (h : solve f = some ans) :
    ans = true ↔ f.Satisfiable := by
  cases eq : compile f with
  | none => simp [solve,eq] at h
  | some e =>
    have reply : run e = some ans := by simpa [solve,eq] using h
    rw [run_exact reply]
    exact ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a eq).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a eq).2.mpr ha⟩⟩

#print axioms no_small_at_fixed
#print axioms tick_resources
#print axioms tick_strict
#print axioms close_joint
#print axioms reachable_resources
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.Dominance
