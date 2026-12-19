import ResidualConditionalHornFeedbackLoop

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (localRows mem_local)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open SourceTorso (regions boundary region_unique boundary_mem)

set_option maxRecDepth 19500
set_option maxHeartbeats 3750000

def Models (p : Config) (a : Nat → Bool) : Prop :=
  p.1.eval a = true ∧ ∀ j ∈ p.2.1,Extends j.1 j.2 a

def WellFormed (p : Config) : Prop :=
  WidthThree p.1 ∧ ∀ j ∈ p.2.1,WidthThree j.1 ∧ j.2.Nodup ∧ j.2 ⊆ p.2.2

def Correct (p : Config) (s : State) : Prop :=
  (∀ a, Models p a → s.1.eval a = true) ∧
    ∀ b,s.2 = some b → (b = true ↔ ∃ a,Models p a)

private theorem board_width {p : Config} {s : State} (well : WellFormed p) (valid : validState p s) :
    WidthThree (p.1 ++ s.1) := by
  intro r hr
  rcases List.mem_append.mp hr with base | added
  · exact well.1 r base
  · have law := (Bool.and_eq_true_iff.mp (admitted.mpr (valid.2 added))).1
    exact of_decide_eq_true law

private theorem report_source {jobs : List Job} {a : Names} {r : Row}
    (hit : some (some r) ∈ jobs.map (inspect a)) : ∃ j ∈ jobs,inspect a j = some (some r) :=
  List.mem_map.mp hit

private theorem apply_correct {p : Config} {s : State} {a : Names}
    (well : WellFormed p) (correct : Correct p s) (model : (p.1 ++ s.1).eval a.contains = true) :
    Correct p (applyReports p.2.2 s.1 (p.2.1.map (inspect a))) := by
  simp only [applyReports]
  split
  next passed =>
    refine ⟨correct.1,?_⟩
    intro b tag
    have yes : b = true := (Option.some.inj tag).symm
    refine iff_of_true yes ⟨a.contains,?_,?_⟩
    · exact (Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using model)).1
    · intro j used
      have reported := List.all_eq_true.mp passed _ (List.mem_map_of_mem used)
      exact inspect_replayed (well.2 j used).1 (well.2 j used).2.1 (beq_iff_eq.mp reported)
  next _ =>
    refine ⟨?_,fun _ bad => by cases bad⟩
    intro b preserves
    rw [CNF.eval_append,Bool.and_eq_true]
    refine ⟨correct.1 b preserves,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨j,used,data⟩ := report_source (new_rows_spec.mp hr).1
    exact (inspect_denial (well.2 j used).1 (well.2 j used).2.1 data).2.1 b (preserves.2 j used)

theorem advance_correct {p : Config} {s : State} (well : WellFormed p)
    (valid : validState p s) (correct : Correct p s) :
    Correct p (advance p s) := by
  simp only [advance]
  split
  · exact correct
  next _ =>
    split
    · exact correct
    next no =>
      refine ⟨correct.1,?_⟩
      intro b tag
      obtain rfl := (Option.some.inj tag).symm
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨a,model⟩
      exact candidate_unsat (board_width well valid) no
        ⟨a,by rw [CNF.eval_append,Bool.and_eq_true]; exact ⟨model.1,correct.1 a model⟩⟩
    next a chosen => exact apply_correct well correct (candidate_sat chosen)

theorem close_correct {p : Config} (well : WellFormed p) : Correct p (close p) := by
  have keeps (n : Nat) : Correct p ((advance p)^[n] start) := by
    induction n with
    | zero => exact ⟨fun _ _ => rfl,fun _ bad => by cases bad⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact advance_correct well (iterate_valid p n) ih
  rw [close_eq_iterate]
  exact keeps _

def config (p : Parts) (g : Rows) : Config := (g,jobs p,p.1.distinctVars)

theorem config_well_formed {p : Parts} {g : Rows} (base : ∀ r ∈ p.1,r.length ≤ 2)
    (width : WidthThree p.2) (hit : frame (p.1,jobs p) = some g) : WellFormed (config p g) := by
  refine ⟨fun r hr => (frame_width base hit r hr).trans (by decide),?_⟩
  intro job seen
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp seen
  exact ⟨fun r hr => width r (mem_local.mp hr).1,(region_unique hb).filter _,
    fun _ hr => (boundary_mem.mp hr).2⟩

theorem config_models {p : Parts} {g : Rows} (width : WidthThree p.2)
    (hit : frame (p.1,jobs p) = some g) (a : Nat → Bool) :
    Models (config p g) a ↔ RegionalModels p a := by
  constructor
  · rintro ⟨yes,localModels⟩
    refine ⟨((finish_reports_eval hit a).mp yes).1,?_⟩
    intro b hb
    exact localModels _ (List.mem_map_of_mem hb)
  · intro model
    refine ⟨frame_preserves_models width hit model,?_⟩
    intro j hj
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    exact model.2 b hb

def solveParts (p : Parts) : Option Bool :=
  (frame (p.1,jobs p)).bind (fun g => (close (config p g)).2)

def run (f : Rows) : Option Bool :=
  if SourceBackdoor.narrow f then solveParts (partition f) else none

def solve (f : Rows) : Option Bool := (run f).orElse (fun _ => PairPorts.solve f)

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
  | none => exact PairPorts.solve_exact (by simpa [solve,first] using hit)
  | some c => exact run_exact (first.trans (by simpa [solve,first] using hit))

def SmallConflicts (j : Job) : Prop :=
  ∀ (a : Nat → Bool) (core : List Lit), core.Sublist (readPins j.2 a) →
    (¬ Feasible j.1 core) → (∀ l ∈ core,Feasible j.1 (without core l)) → core.length ≤ 3

private theorem bad_report_learns {p : Config} {j : Job} {a : Names}
    (well : WellFormed p) (used : j ∈ p.2.1) (ready : Fits 2 j.1) (small : SmallConflicts j)
    (bad : inspect a j ≠ some none) :
    ∃ r,inspect a j = some (some r) ∧ r ∈ catalogue p ∧ r.eval a.contains = false := by
  let pins := readPins j.2 a.contains
  have width := (well.2 j used).1
  have unique := (well.2 j used).2.1
  have distinct : (pins.map Prod.fst).Nodup := by
    simpa [pins,readPins,List.map_map,Function.comp_def] using unique
  have known := all_port_queries_decide width ready pins
  change (probe j.1 pins).isSome = true at known
  cases vote : probe j.1 pins with
  | none => simp [vote] at known
  | some b =>
    cases b with
    | true =>
      apply (bad ?_).elim
      change (if probe j.1 pins == some true then some none else
        (explain j.1 pins).map (some ∘ blocker)) = _
      simp [vote]
    | false =>
      let core := pins.foldl (dropIfImpossible j.1) pins
      have got : explain j.1 pins = some core := by simp [explain,vote,core]
      have reported : inspect a j = some (some (blocker core)) := by
        change (if probe j.1 pins == some true then some none else
          (explain j.1 pins).map (some ∘ blocker)) = _
        simp [vote,got]
      have exactCore := explain_exact width ready distinct got
      have properties := inspect_denial width unique reported
      refine ⟨blocker core,reported,admitted.mp ?_,properties.1⟩
      apply Bool.and_eq_true_iff.mpr
      exact ⟨decide_eq_true_eq.mpr ((blocker_length core).trans_le
        (small _ _ exactCore.1 exactCore.2.1 exactCore.2.2)),
        List.all_eq_true.mpr (fun l hl => List.contains_iff_mem.mpr ((well.2 j used).2.2 (properties.2.2 l hl)))⟩

theorem close_total_of_small_conflicts {p : Config} (well : WellFormed p)
    (localFit : ∀ j ∈ p.2.1,Fits 2 j.1) (small : ∀ j ∈ p.2.1,SmallConflicts j)
    (finalFit : Fits 2 (p.1 ++ (close p).1)) : ((close p).2).isSome = true := by
  let s := close p
  have valid : validState p s := by rw [show s = _ from close_eq_iterate p]; exact iterate_valid p (bound p)
  have stable := close_fixed p
  change advance p s = s at stable
  cases status : s.2 with
  | some b => rfl
  | none =>
    have ready := candidate_total (board_width well valid) finalFit
    cases answer : candidate (p.1 ++ s.1) with
    | none => simp [answer] at ready
    | some result =>
      cases result with
      | none =>
        have impossible : some false = none := by
          have eq := congrArg Prod.snd stable
          simp [advance,status,answer] at eq
        cases impossible
      | some a =>
        let reports := p.2.1.map (inspect a)
        have changed : applyReports p.2.2 s.1 reports = s := by
          simpa [advance,status,answer,reports] using stable
        by_cases all : reports.all (· == some none) = true
        · have impossible : some true = none := by
            simpa [applyReports,all,status] using congrArg Prod.snd changed
          cases impossible
        · have bad : ∃ j ∈ p.2.1,inspect a j ≠ some none := by
            by_contra! no
            exact all (List.all_eq_true.mpr fun entry seen => by
              obtain ⟨j,hj,rfl⟩ := List.mem_map.mp seen
              simp [no j hj])
          obtain ⟨j,used,notReplay⟩ := bad
          obtain ⟨r,reported,allowed,rejects⟩ :=
            bad_report_learns well used (localFit j used) (small j used) notReplay
          have model := candidate_sat answer
          have fresh : r ∉ s.1 := by
            intro already
            have yes := (CNF.eval_eq_true_iff ..).mp model r (List.mem_append_right _ already)
            exact Bool.noConfusion (rejects.symm.trans yes)
          have addition : r ∈ newRows p.2.2 s.1 reports :=
            new_rows_spec.mpr ⟨List.mem_map.mpr ⟨j,used,reported⟩,allowed,fresh⟩
          have eq : s.1 ++ newRows p.2.2 s.1 reports = s.1 := by
            simpa [applyReports,all] using congrArg Prod.fst changed
          exact (fresh (eq ▸ List.mem_append_right _ addition)).elim

#print axioms advance_correct
#print axioms close_correct
#print axioms solve_parts_exact
#print axioms solve_exact
#print axioms close_total_of_small_conflicts

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback
