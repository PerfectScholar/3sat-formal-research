import ResidualNAEQuadraticCliquePairSummary
import ResidualNAEQuadraticBudgetStorage

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PairBoundary.Summary

open Cslib.Logic.PL
open Iteration (Feasible evalInteger evalInteger_exact live_hit)

set_option maxHeartbeats 2900000

def patches (clauses : Nat) (p : Key) (xs : List Coupling) : List Energy :=
  (pieces p xs).map (patch clauses p)

def assemble (target : Int) (rs : List Energy) : Energy :=
  (target - (rs.map Prod.fst).sum,rs.flatMap Prod.snd)

def rawRewrite (clauses : Nat) (p : Key) (e : Energy) : Energy := assemble e.1 (patches clauses p e.2)

private theorem patch_sum (clauses : Nat) (p : Key) (e : Energy) (a : Nat → Bool) :
    ((pieces p e.2).map (fun ys => score (patch clauses p ys) a)).sum =
      (patches clauses p e.2 |>.map Prod.fst).sum + evalInteger (rawRewrite clauses p e).2 a := by
  let rs := patches clauses p e.2
  have head : ((pieces p e.2).map (fun ys => score (patch clauses p ys) a)).sum = (rs.map (fun r => score r a)).sum :=
    by simp only [rs,patches,List.map_map,Function.comp_def]
  rw [head]
  change _ = (rs.map Prod.fst).sum + evalInteger (rs.flatMap Prod.snd) a
  simp only [score,List.sum_map_add,evalInteger,Articulation.sum_flat]

theorem raw_rewrite_lift {p : Key} (apart : p.1 ≠ p.2) (clauses : Nat) (e : Energy) (a : Nat → Bool) :
    ∃ b, evalInteger e.2 b = ((patches clauses p e.2).map Prod.fst).sum + evalInteger (rawRewrite clauses p e).2 a := by
  obtain ⟨b,_,exactValue⟩ := realize_piece_values apart (xs := e.2) (b := relative p a)
    (cost := fun ys => score (patch clauses p ys) a) (fun ys _ => (patch_values apart clauses ys a).2)
  rw [patch_sum] at exactValue
  exact ⟨b,exactValue⟩

theorem raw_rewrite_exact {p : Key} (apart : p.1 ≠ p.2) (clauses : Nat) (e : Energy) :
    Feasible (rawRewrite clauses p e) ↔ Feasible e := by
  let out := rawRewrite clauses p e
  let offset := ((patches clauses p e.2).map Prod.fst).sum
  have threshold : out.1 = e.1 - offset := rfl
  change (∃ a, energyCost a out.2 ≤ (out.1 : ℚ)) ↔ ∃ a, energyCost a e.2 ≤ (e.1 : ℚ)
  simp only [← evalInteger_exact,Int.cast_le]
  constructor
  · rintro ⟨a,le⟩
    obtain ⟨b,exactValue⟩ := raw_rewrite_lift apart clauses e a
    change evalInteger e.2 b = offset + evalInteger out.2 a at exactValue
    exact ⟨b,by omega⟩
  · rintro ⟨a,le⟩
    have comparison := List.sum_le_sum (l := pieces p e.2) (f := fun ys => score (patch clauses p ys) a)
      (g := fun ys => evalInteger ys a) (fun ys _ => (patch_values apart clauses ys a).1)
    rw [patch_sum,eval_pieces] at comparison
    exact ⟨a,by change offset + evalInteger out.2 a ≤ evalInteger e.2 a at comparison; omega⟩

private theorem raw_rewrite_mass {p : Key} (apart : p.1 ≠ p.2) (clauses : Nat) (e : Energy) :
    Budget.mass (rawRewrite clauses p e) ≤ Budget.mass e := by
  let rs := patches clauses p e.2
  have mass : (rs.map Budget.mass).sum ≤ Budget.edgeMass e.2 := by
    change (((pieces p e.2).map (patch clauses p)).map Budget.mass).sum ≤ _
    rw [List.map_map]
    have comparison := List.sum_le_sum (l := pieces p e.2) (f := fun ys => Budget.mass (patch clauses p ys))
      (g := Budget.edgeMass) (fun ys _ => patch_mass apart clauses ys)
    change _ ≤ ((pieces p e.2).map (fun ys => (ys.map (fun r => r.2.natAbs)).sum)).sum at comparison
    rw [pieces_charge] at comparison
    exact comparison
  have shift (ls : List Int) : ls.sum.natAbs ≤ (ls.map Int.natAbs).sum := by
    induction ls with
    | nil => decide
    | cons x xs ih => exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)
  have head : (e.1 - (rs.map Prod.fst).sum).natAbs ≤ e.1.natAbs + (rs.map (fun r => r.1.natAbs)).sum := by
    rw [sub_eq_add_neg]
    have bound := Int.natAbs_add_le e.1 (-(rs.map Prod.fst).sum)
    rw [Int.natAbs_neg] at bound
    exact bound.trans (Nat.add_le_add_left (by simpa only [List.map_map,Function.comp_def] using shift (rs.map Prod.fst)) _)
  change (e.1 - (rs.map Prod.fst).sum).natAbs + Budget.edgeMass (rs.flatMap Prod.snd) ≤
    e.1.natAbs + Budget.edgeMass e.2
  change (rs.map (fun r => r.1.natAbs + Budget.edgeMass r.2)).sum ≤ Budget.edgeMass e.2 at mass
  rw [List.sum_map_add] at mass
  have stored : Budget.edgeMass (rs.flatMap Prod.snd) = (rs.map (fun r => Budget.edgeMass r.2)).sum :=
    Articulation.sum_flat rs Prod.snd (fun r => r.2.natAbs)
  rw [stored]
  omega

private theorem raw_rewrite_names {p : Key} {e : Energy} (candidate : p ∈ candidates e.2) (clauses : Nat) :
    liveNames (rawRewrite clauses p e).2 ⊆ liveNames e.2 := by
  intro v hv
  obtain ⟨r,hr,loc⟩ := live_hit.mp hv
  obtain ⟨x,hx,used⟩ := List.mem_flatMap.mp hr
  obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hx
  rcases patch_rows used with old | boundary
  · exact live_hit.mpr ⟨r,(piece_sublist hy).subset old,loc⟩
  · rw [boundary] at loc
    obtain ⟨left,right,_⟩ := candidate_spec.mp candidate
    rcases loc with rfl | rfl
    · exact left
    · exact right

def rewriteAt (clauses : Nat) (e : Energy) (p : Key) : Option Energy :=
  let result := Budget.normalize (rawRewrite clauses p e)
  if result.2.length < e.2.length then some result else none

def next (clauses : Nat) (e : Energy) : Option Energy :=
  (candidates e.2).findSome? (rewriteAt clauses e)

def step (clauses : Nat) (e : Energy) : Energy := (next clauses e).getD e

def close (clauses : Nat) (e : Energy) : Energy := (step clauses)^[e.2.length] (Budget.normalize e)

theorem rewrite_read {clauses : Nat} {p : Key} {e r : Energy} (hit : rewriteAt clauses e p = some r) :
    r = Budget.normalize (rawRewrite clauses p e) ∧ r.2.length < e.2.length := by
  let out := Budget.normalize (rawRewrite clauses p e)
  change (if out.2.length < e.2.length then some out else none) = some r at hit
  split at hit
  · rename_i shorter
    have eq := (Option.some.inj hit).symm
    exact ⟨eq,by rw [eq]; exact shorter⟩
  · contradiction

theorem next_witness {clauses : Nat} {e r : Energy} (hit : next clauses e = some r) :
    ∃ p ∈ candidates e.2, rewriteAt clauses e p = some r := by
  obtain ⟨_,p,_,partition,choice,_⟩ := List.findSome?_eq_some_iff.mp hit
  have candidate : p ∈ candidates e.2 := by rw [partition]; exact List.mem_append_right _ List.mem_cons_self
  exact ⟨p,candidate,choice⟩

theorem next_exact {clauses : Nat} {e r : Energy} (hit : next clauses e = some r) :
    (Feasible r ↔ Feasible e) ∧ r.2.length < e.2.length ∧ Budget.mass r ≤ Budget.mass e ∧
      liveNames r.2 ⊆ liveNames e.2 := by
  obtain ⟨p,candidate,choice⟩ := next_witness hit
  have apart := Nat.ne_of_lt (candidate_spec.mp candidate).2.2
  obtain ⟨eq,shorter⟩ := rewrite_read choice
  refine ⟨?_,shorter,?_,?_⟩ <;> rw [eq]
  · exact (Budget.normalize_feasible _).trans (raw_rewrite_exact apart clauses e)
  · exact (Budget.transport_mass [] _).trans (raw_rewrite_mass apart clauses e)
  · exact fun _ hv => raw_rewrite_names candidate clauses (Budget.normalize_names _ hv)

theorem step_exact (clauses : Nat) (e : Energy) : Feasible (step clauses e) ↔ Feasible e := by
  cases h : next clauses e with
  | none => simp [step,h]
  | some r => simpa only [step,h,Option.getD_some] using (next_exact h).1

private theorem iterate_exact (clauses : Nat) (e : Energy) (i : Nat) :
    Feasible ((step clauses)^[i] e) ↔ Feasible e := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',step_exact,ih]

theorem close_exact (clauses : Nat) (e : Energy) : Feasible (close clauses e) ↔ Feasible e :=
  (iterate_exact clauses (Budget.normalize e) e.2.length).trans (Budget.normalize_feasible e)

private theorem iterate_fixed (clauses : Nat) (e : Energy) (i : Nat) (fuel : e.2.length ≤ i) :
    step clauses ((step clauses)^[i] e) = (step clauses)^[i] e := by
  induction i generalizing e with
  | zero =>
    cases h : next clauses e with
    | none => simp [step,h]
    | some r => have short := (next_exact h).2.1; omega
  | succ i ih =>
    cases h : next clauses e with
    | none =>
      have eq : step clauses e = e := by simp [step,h]
      rw [Function.iterate_fixed eq,eq]
    | some r =>
      have short := (next_exact h).2.1
      rw [Function.iterate_succ_apply,show step clauses e = r by simp [step,h]]
      exact ih r (by omega)

theorem close_fixed (clauses : Nat) (e : Energy) : step clauses (close clauses e) = close clauses e :=
  iterate_fixed clauses (Budget.normalize e) e.2.length (Budget.transport_count [] e)

theorem iterate_resources (clauses : Nat) (e : Energy) (i : Nat) :
    let r := (step clauses)^[i] (Budget.normalize e)
    Budget.mass r ≤ Budget.mass e ∧ r.2.length ≤ e.2.length ∧ liveNames r.2 ⊆ liveNames e.2 := by
  induction i with
  | zero => exact ⟨Budget.transport_mass [] e,Budget.transport_count [] e,Budget.normalize_names e⟩
  | succ i ih =>
    let r := (step clauses)^[i] (Budget.normalize e)
    change Budget.mass r ≤ Budget.mass e ∧ r.2.length ≤ e.2.length ∧ liveNames r.2 ⊆ liveNames e.2 at ih
    simp only [Function.iterate_succ_apply']
    change Budget.mass (step clauses r) ≤ Budget.mass e ∧ (step clauses r).2.length ≤ e.2.length ∧
      liveNames (step clauses r).2 ⊆ liveNames e.2
    cases h : next clauses r with
    | none => simpa only [step,h,Option.getD_none] using ih
    | some out =>
      obtain ⟨_,shorter,mass,names⟩ := next_exact h
      simpa only [step,h,Option.getD_some] using
        (show Budget.mass out ≤ Budget.mass e ∧ out.2.length ≤ e.2.length ∧ liveNames out.2 ⊆ liveNames e.2 from
          ⟨mass.trans ih.1,shorter.le.trans ih.2.1,fun _ hv => ih.2.2 (names hv)⟩)

def run (clauses : Nat) (e : Energy) : Option Bool :=
  (PairBoundary.run clauses e).orElse (fun _ => PairBoundary.run clauses (close clauses e))

def solve (f : CNF Nat) : Option Bool := (compile f).bind (run f.length)

private theorem base_run_exact {clauses : Nat} {e : Energy} {ans : Bool}
    (h : PairBoundary.run clauses e = some ans) : ans = true ↔ Feasible e := by
  cases one : Articulation.fast clauses e with
  | some b => exact Articulation.fast_exact (show Articulation.fast clauses e = some ans by simpa [PairBoundary.run,one] using h)
  | none =>
    cases two : PairBoundary.fast clauses e with
    | some b => exact PairBoundary.fast_exact (show PairBoundary.fast clauses e = some ans by simpa [PairBoundary.run,one,two] using h)
    | none => exact Bridge.run_exact (by simpa [PairBoundary.run,one,two] using h)

theorem run_exact {clauses : Nat} {e : Energy} {ans : Bool} (result : run clauses e = some ans) :
    ans = true ↔ Feasible e := by
  cases first : PairBoundary.run clauses e with
  | some b => exact base_run_exact (show PairBoundary.run clauses e = some ans by simpa [run,first] using result)
  | none => exact (base_run_exact (show PairBoundary.run clauses (close clauses e) = some ans by
      simpa [run,first] using result)).trans (close_exact clauses e)

theorem solve_exact {f : CNF Nat} {ans : Bool} (result : solve f = some ans) : ans = true ↔ f.Satisfiable := by
  cases source : compile f with
  | none => simp [solve,source] at result
  | some e =>
    have accepted : run f.length e = some ans := by simpa [solve,source] using result
    exact (run_exact accepted).trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mpr ha⟩⟩

#print axioms raw_rewrite_exact
#print axioms raw_rewrite_lift
#print axioms next_exact
#print axioms close_exact
#print axioms close_fixed
#print axioms iterate_resources
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PairBoundary.Summary
