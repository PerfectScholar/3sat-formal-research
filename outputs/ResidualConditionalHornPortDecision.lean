import ResidualConditionalHornPortHull

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (localRows mem_local)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open SourceTorso (regions boundary region_unique)

set_option maxRecDepth 19500
set_option maxHeartbeats 3550000

abbrev Job := Rows × Names
abbrev Plan := Rows × List Job

def jobs (p : Parts) : List Job :=
  (regions p.2).map (fun b => (localRows p.2 b,boundary p.1.distinctVars b))

def frame (p : Plan) : Option Rows :=
  finishReports p.1 (p.2.map (fun j => hull j.1 j.2))

def recheck (g : Rows) (j : Job) : Option Bool :=
  probe j.1 (readPins j.2 (TwoSAT.assignment g))

def replay (g : Rows) (js : List Job) : Bool :=
  js.all (fun j => recheck g j == some true)

def decideFrame (g : Rows) (js : List Job) : Option Bool :=
  if TwoSAT.solve g then
    if replay g js then some true else none
  else some false

def solvePlan (p : Plan) : Option Bool := (frame p).bind (fun g => decideFrame g p.2)

def run (f : Rows) : Option Bool :=
  if SourceBackdoor.narrow f then
    let p := partition f
    solvePlan (p.1,jobs p)
  else none

def solve (f : Rows) : Option Bool := (run f).orElse (fun _ => Regional.solve f)

private theorem job_width {p : Parts} (width : WidthThree p.2) {j : Job} (seen : j ∈ jobs p) :
    WidthThree j.1 := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp seen
  exact fun r hr => width r (mem_local.mp hr).1

private theorem job_distinct {p : Parts} {j : Job} (seen : j ∈ jobs p) : j.2.Nodup := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp seen
  exact (region_unique hb).filter _

theorem frame_width {p : Plan} {g : Rows}
    (base : ∀ r ∈ p.1,r.length ≤ 2) (hit : frame p = some g) : ∀ r ∈ g,r.length ≤ 2 := by
  intro r hr
  rcases (report_mem hit r).mp hr with inBase | ⟨s,reported,inside⟩
  · exact base r inBase
  · obtain ⟨j,_,got⟩ := List.mem_map.mp reported
    exact hull_width got r inside

private theorem frame_has_hull {p : Plan} {g : Rows} {j : Job}
    (hit : frame p = some g) (seen : j ∈ p.2) : ∃ s,hull j.1 j.2 = some s := by
  have ready := List.all_eq_true.mp (reports_ready hit) _ (List.mem_map_of_mem seen)
  cases built : hull j.1 j.2 with
  | none => simp [built] at ready
  | some s => exact ⟨s,rfl⟩

private theorem regional_iff_jobs (p : Parts) (a : Nat → Bool) :
    RegionalModels p a ↔ p.1.eval a = true ∧ ∀ j ∈ jobs p,Extends j.1 j.2 a := by
  simp only [RegionalModels,jobs,List.forall_mem_map,Extends]

theorem frame_preserves_models {p : Parts} {g : Rows} (width : WidthThree p.2)
    (hit : frame (p.1,jobs p) = some g) {a : Nat → Bool} (model : RegionalModels p a) :
    g.eval a = true := by
  obtain ⟨base,localModels⟩ := (regional_iff_jobs p a).mp model
  apply (finish_reports_eval hit a).mpr
  refine ⟨base,?_⟩
  intro s seen
  obtain ⟨j,used,got⟩ := List.mem_map.mp seen
  exact hull_overapproximates (job_width width used) got (localModels j used)

theorem replay_preserves_models {p : Parts} {g : Rows} (width : WidthThree p.2)
    (hit : frame (p.1,jobs p) = some g)
    (model : g.eval (TwoSAT.assignment g) = true) (passes : replay g (jobs p) = true) :
    RegionalModels p (TwoSAT.assignment g) := by
  apply (regional_iff_jobs p _).mpr
  refine ⟨((finish_reports_eval hit _).mp model).1,?_⟩
  intro j used
  have yes := beq_iff_eq.mp (List.all_eq_true.mp passes j used)
  exact (replay_exact (job_width width used) (job_distinct used) yes).mp rfl

theorem solve_parts_exact {p : Parts} {b : Bool} (base : ∀ r ∈ p.1,r.length ≤ 2)
    (body : ∀ r ∈ p.2,r ≠ [] ∧ r.length ≤ 3) (hit : solvePlan (p.1,jobs p) = some b) :
    b = true ↔ (p.1 ++ p.2).Satisfiable := by
  have width : WidthThree p.2 := fun r hr => (body r hr).2
  obtain ⟨g,built,answer⟩ := Option.bind_eq_some_iff.mp hit
  rw [← regional_models_exact p (fun r hr => (body r hr).1)]
  simp only [decideFrame] at answer
  split at answer
  next yes =>
    split at answer
    next pass =>
      have eq : b = true := (Option.some.inj answer).symm
      have model := TwoSAT.eval_assignment_of_mem ((TwoSAT.solve_eq_true_iff_mem g).mp yes)
      exact iff_of_true eq ⟨_,replay_preserves_models width built model pass⟩
    next => contradiction
  next no =>
    have eq : b = false := (Option.some.inj answer).symm
    subst b
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨a,model⟩
    exact no ((TwoSAT.solve_eq_true_iff g).mpr
      ⟨frame_width base built,⟨a,frame_preserves_models width built model⟩⟩)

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
  | none => exact Regional.solve_exact (by simpa [solve,first] using hit)
  | some c => exact run_exact (first.trans (by simpa [solve,first] using hit))

theorem frame_total {p : Parts} (width : WidthThree p.2) (ready : ∀ j ∈ jobs p,Fits 2 j.1) :
    ∃ g,frame (p.1,jobs p) = some g := by
  let reports := (jobs p).map (fun j => hull j.1 j.2)
  have complete : reports.all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro s seen
    obtain ⟨j,used,rfl⟩ := List.mem_map.mp seen
    obtain ⟨g,hit⟩ := hull_total (job_width width used) (ready j used) j.2
    simp [hit]
  exact ⟨SourceTorso.assemble p.1 reports,by change finishReports p.1 reports = _; simp [finishReports,complete]⟩

theorem successful_frame_replay {p : Parts} {g : Rows} (width : WidthThree p.2)
    (ready : ∀ j ∈ jobs p,Fits 2 j.1) (closed : ∀ j ∈ jobs p,Closed j.1 j.2)
    (hit : frame (p.1,jobs p) = some g) (model : g.eval (TwoSAT.assignment g) = true) :
    replay g (jobs p) = true := by
  apply List.all_eq_true.mpr
  intro j used
  let a := TwoSAT.assignment g
  obtain ⟨s,got⟩ := frame_has_hull hit used
  have inside := ((finish_reports_eval hit a).mp model).2 s (List.mem_map.mpr ⟨j,used,got⟩)
  have localModel := ((hull_represents (job_width width used) got).mpr (closed j used) a).mp inside
  have defined := all_port_queries_decide (job_width width used) (ready j used) (readPins j.2 a)
  cases answer : recheck g j with
  | none =>
    change (recheck g j).isSome = true at defined
    simp [answer] at defined
  | some b =>
    have value := (replay_exact (job_width width used) (job_distinct used) answer).mpr localModel
    simp [value]

theorem solve_parts_total {p : Parts} (width : WidthThree p.2)
    (ready : ∀ j ∈ jobs p,Fits 2 j.1) (closed : ∀ j ∈ jobs p,Closed j.1 j.2) :
    ∃ b,solvePlan (p.1,jobs p) = some b := by
  obtain ⟨g,got⟩ := frame_total width ready
  by_cases yes : TwoSAT.solve g = true
  · have model := TwoSAT.eval_assignment_of_mem ((TwoSAT.solve_eq_true_iff_mem g).mp yes)
    have replays := successful_frame_replay width ready closed got model
    exact ⟨true,by simp [solvePlan,got,decideFrame,yes,replays]⟩
  · exact ⟨false,by simp [solvePlan,got,decideFrame,yes]⟩

theorem failed_replay_has_nonbinary {p : Parts} {g : Rows} (width : WidthThree p.2)
    (ready : ∀ j ∈ jobs p,Fits 2 j.1)
    (hit : frame (p.1,jobs p) = some g) (safe : g.eval (TwoSAT.assignment g) = true)
    (failed : replay g (jobs p) = false) : ∃ j ∈ jobs p,¬ Closed j.1 j.2 := by
  by_contra! all
  have yes := successful_frame_replay width ready all hit safe
  exact Bool.noConfusion (failed.symm.trans yes)

#print axioms frame_width
#print axioms frame_preserves_models
#print axioms solve_parts_exact
#print axioms run_exact
#print axioms solve_exact
#print axioms frame_total
#print axioms solve_parts_total
#print axioms failed_replay_has_nonbinary

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts
