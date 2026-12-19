import ResidualConditionalHornFactoredBlockers

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 19500
set_option maxHeartbeats 3650000

def available (p : Config) (selected : Names) : Names :=
  p.2.2.filter (fun v => selected.contains (external v))

private theorem available_exact {p : Config} {selected : Names} {v : Nat} (used : v ∈ p.2.2) :
    (available p selected).contains v = selected.contains (external v) := by
  apply Bool.eq_iff_iff.mpr
  simp [available,List.mem_filter,used]

def admissible (names : Names) (r : Row) : Bool :=
  decide (r.length ≤ names.length) && r.all (fun l => names.contains l.1)

def freshRows (names : Names) (old : Rows) (reports : List Report) : Rows :=
  (reports.filterMap Option.join).dedup.filter (fun r => admissible names r && !old.contains r)

theorem fresh_rows_count (names : Names) (old : Rows) (reports : List Report) :
    (freshRows names old reports).length ≤ reports.length :=
  (List.length_filter_le ..).trans ((List.dedup_sublist _).length_le.trans (List.length_filterMap_le ..))

def applyReports (names : Names) (old : Rows) (reports : List Report) : State :=
  if reports.all (· == some none) then (old,some true) else (old ++ freshRows names old reports,none)

def propose (p : Config) (s : State) : Option (Option Names) :=
  candidate (pack (p.1 ++ s.1))

def advance (p : Config) (s : State) : State :=
  if s.2.isSome then s else
  match propose p s with
  | none => s
  | some none => (s.1,some false)
  | some (some bits) => applyReports p.2.2 s.1 (p.2.1.map (inspect (available p bits)))

def tick (p : Config) (s : State × Bool) : State × Bool :=
  if s.2 then s else
    let changed := advance p s.1
    (changed,changed == s.1)

def budget (p : Config) : Nat := p.1.length + p.2.1.length + p.2.2.length + 1

def close (p : Config) : State := ((tick p)^[budget p] (start,false)).1

def Bounded (p : Config) (n : Nat) (s : State) : Prop :=
  s.1.length ≤ n*p.2.1.length ∧
    ∀ r ∈ s.1,r.length ≤ p.2.2.length ∧ ∀ l ∈ r,l.1 ∈ p.2.2

theorem tick_bounds {p : Config} {n : Nat} {s : State × Bool} (known : Bounded p n s.1) :
    Bounded p (n+1) (tick p s).1 := by
  have wider : Bounded p (n+1) s.1 := by
    refine ⟨known.1.trans ?_,known.2⟩
    rw [Nat.succ_mul]
    omega
  simp only [tick]
  split
  · exact wider
  next _ =>
    unfold advance
    split
    · exact wider
    next _ =>
      split
      · exact wider
      · exact wider
      next a _ =>
        unfold applyReports
        split
        · exact wider
        next _ =>
          constructor
          · have new := fresh_rows_count p.2.2 s.1.1 (p.2.1.map (inspect (available p a)))
            rw [List.length_map] at new
            have oldSize := known.1
            simp only [List.length_append,Nat.succ_mul]
            omega
          · intro r used
            rcases List.mem_append.mp used with old | new
            · exact known.2 r old
            · have good := (Bool.and_eq_true_iff.mp (List.mem_filter.mp new).2).1
              have checks := Bool.and_eq_true_iff.mp good
              exact ⟨of_decide_eq_true checks.1, fun l hl => List.contains_iff_mem.mp
                (List.all_eq_true.mp checks.2 l hl)⟩

theorem iteration_bounds (p : Config) (n : Nat) :
    Bounded p n ((tick p)^[n] (start,false)).1 := by
  induction n with
  | zero => exact ⟨Nat.zero_le _,fun _ used => (List.not_mem_nil used).elim⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact tick_bounds ih

theorem fresh_report {names : Names} {old : Rows} {reports : List Report} {r : Row}
    (used : r ∈ freshRows names old reports) : some (some r) ∈ reports := by
  have seen := List.mem_dedup.mp (List.mem_filter.mp used).1
  obtain ⟨report,listed,found⟩ := List.mem_filterMap.mp seen
  cases report with
  | none => cases found
  | some value =>
    cases value with
    | none => cases found
    | some row =>
      obtain rfl := Option.some.inj found
      exact listed

private theorem preserves_extends {j : Job} {a b : Nat → Bool}
    (same : ∀ v ∈ j.2,a v = b v) (yes : Extends j.1 j.2 a) : Extends j.1 j.2 b := by
  obtain ⟨x,model,agrees⟩ := yes
  exact ⟨x,model,fun v used => (agrees v used).trans (same v used)⟩

private theorem apply_correct {p : Config} {s : State} {selected : Names}
    (well : WellFormed p) (correct : Correct p s)
    (model : (p.1 ++ s.1).eval (selected.contains ∘ external) = true) :
    Correct p (applyReports p.2.2 s.1 (p.2.1.map (inspect (available p selected)))) := by
  simp only [applyReports]
  split
  next all =>
    refine ⟨correct.1,?_⟩
    intro b status
    have yes : b = true := (Option.some.inj status).symm
    refine iff_of_true yes ⟨selected.contains ∘ external,?_,?_⟩
    · exact (Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using model)).1
    · intro j used
      have report := beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem used))
      have shape := well.2 j used
      apply preserves_extends (fun v hv => available_exact (shape.2.2 hv))
      exact inspect_replayed shape.1 shape.2.1 report
  next _ =>
    refine ⟨?_,fun _ bad => by cases bad⟩
    intro b preserves
    rw [CNF.eval_append,Bool.and_eq_true]
    refine ⟨correct.1 b preserves,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    obtain ⟨j,job,reported⟩ := List.mem_map.mp (fresh_report used)
    have shape := well.2 j job
    exact (inspect_denial shape.1 shape.2.1 reported).2.1 b (preserves.2 j job)

theorem advance_correct {p : Config} {s : State} (well : WellFormed p) (correct : Correct p s) :
    Correct p (advance p s) := by
  simp only [advance]
  split
  · exact correct
  next _ =>
    split
    · exact correct
    next no =>
      refine ⟨correct.1,?_⟩
      intro b status
      obtain rfl := (Option.some.inj status).symm
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨a,model⟩
      have checked : (p.1 ++ s.1).eval a = true := by
        rw [CNF.eval_append,Bool.and_eq_true]
        exact ⟨model.1,correct.1 a model⟩
      exact candidate_unsat (pack_width (p.1 ++ s.1)) no ⟨_,pack_extends checked⟩
    next a yes => exact apply_correct well correct (pack_reflects (candidate_sat yes))

theorem close_correct {p : Config} (well : WellFormed p) : Correct p (close p) := by
  have keeps (n : Nat) : Correct p ((tick p)^[n] (start,false)).1 := by
    induction n with
    | zero => exact ⟨fun _ _ => rfl,fun _ bad => by cases bad⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      unfold tick
      split
      · exact ih
      · exact advance_correct well ih
  exact keeps _

def solveParts (p : Parts) : Option Bool :=
  (frame (p.1,jobs p)).bind (fun g => (close (config p g)).2)

def run (f : Rows) : Option Bool :=
  if SourceBackdoor.narrow f then solveParts (partition f) else none

def solve (f : Rows) : Option Bool := (run f).orElse (fun _ => Feedback.solve f)

theorem solve_parts_exact {p : Parts} {b : Bool} (base : ∀ r ∈ p.1,r.length ≤ 2)
    (body : ∀ r ∈ p.2,r ≠ [] ∧ r.length ≤ 3) (hit : solveParts p = some b) :
    b = true ↔ (p.1 ++ p.2).Satisfiable := by
  have width : WidthThree p.2 := fun r hr => (body r hr).2
  obtain ⟨g,built,answer⟩ := Option.bind_eq_some_iff.mp hit
  rw [← regional_models_exact p (fun r hr => (body r hr).1)]
  exact ((close_correct (config_well_formed base width built)).2 b answer).trans
    (exists_congr (config_models width built))

theorem run_exact {f : Rows} {b : Bool} (hit : run f = some b) : b = true ↔ f ∈ ThreeSAT := by
  simp only [run] at hit
  split at hit
  next yes =>
    have width := (SourceBackdoor.narrow_iff f).mp yes
    change b = true ↔ (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
    rw [and_iff_right width,solve_parts_exact (partition_binary f) (partition_body f) hit]
    exact exists_congr fun a => by rw [CNF.eval_append,Bool.and_eq_true,partition_eval width]
  next => contradiction

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases first : run f with
  | none => exact Feedback.solve_exact (by simpa [solve,first] using hit)
  | some c => exact run_exact (first.trans (by simpa [solve,first] using hit))

#print axioms fresh_rows_count
#print axioms iteration_bounds
#print axioms advance_correct
#print axioms close_correct
#print axioms solve_parts_exact
#print axioms run_exact
#print axioms solve_exact

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored
