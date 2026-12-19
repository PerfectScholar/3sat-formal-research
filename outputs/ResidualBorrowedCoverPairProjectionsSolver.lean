import ResidualBorrowedCoverPairProjections

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.PairProjection

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1400000

def oneBlock (rows : Names) (js : List Job) (ms : Marks) (ns : Names) : Block :=
  (localLeft rows ns,localJobs ns js,localMarks ns ms)

def blocks (rows : Names) (js : List Job) (ms : Marks) : List Block :=
  (parts rows js).map (oneBlock rows js ms)

def prepared (f : Rows) : Marks × List Block :=
  let js := catalogue f
  let ms := observed (collisions f) js
  (ms,blocks (List.range (domains f).length) js ms)

def reduced (table : Rows) (ms : Marks) (bs : List Block) : Rows :=
  globalClauses table ms ++ bs.flatMap clauses

def outputNames (g : Rows) (bs : List Block) : List Nat :=
  (bs.flatMap (fun b => trial b (TwoSAT.assignment g))).map Prod.fst

def validate (f : Rows) (vs : List Nat) : Verdict :=
  if f.eval vs.contains then some (some vs) else none

def decideReduced (f g : Rows) (bs : List Block) : Verdict :=
  if TwoSAT.solve g then validate f (outputNames g bs) else some none

def solveProjected (f : Rows) : Verdict :=
  if f.all legalRow then
    let data := prepared f
    decideReduced f (reduced (collisions f) data.1 data.2) data.2
  else none

def HasMajority (f : Rows) : Prop := ∀ b ∈ (prepared f).2,MajorityClosed b

theorem reduced_width (table : Rows) (ms : Marks) (bs : List Block) :
    ∀ r ∈ reduced table ms bs,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with cross | inside
  · obtain ⟨x,_,rest⟩ := List.mem_flatMap.mp cross
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp rest
    exact le_rfl
  · obtain ⟨b,_,used⟩ := List.mem_flatMap.mp inside
    exact clauses_width b r used

theorem block_scope {rows ns : Names} {js : List Job} {ms : Marks}
    (scope : InScope (rows.map rowKey) js) : Scoped (oneBlock rows js ms ns) :=
  local_scope scope

theorem block_marks {rows ns : Names} {js : List Job} {table : Rows} :
    marksCovered (oneBlock rows js (observed table js) ns) := by
  intro mark hm
  obtain ⟨used,belongs⟩ := local_mark_iff.mp hm
  exact local_jobs_iff.mpr ⟨mark_source used,belongs⟩

theorem block_indices {rows ns : Names} {js : List Job} {table : Rows} :
    (((oneBlock rows js (observed table js) ns).2.2).map Prod.snd).Nodup :=
  (List.filter_sublist.map Prod.snd).nodup (marks_idx_unique table js)

private theorem full_to_reduced {rows : Names} {js ps : List Job} {table : Rows}
    (unique : rows.Nodup) (scope : InScope (rows.map rowKey) js) (full : Full (rows.map rowKey) js ps)
    (safe : Safe table ps) : (reduced table (observed table js) (blocks rows js (observed table js))).Satisfiable := by
  let ms := observed table js
  let a (i : Nat) := ms.any (fun m => m.2 == i && ps.contains m.1)
  have assigned : ∀ m ∈ ms,Status ps a m := by
    intro m hm
    constructor
    · intro on
      obtain ⟨t,ht,exam⟩ := List.any_eq_true.mp on
      obtain ⟨same,inP⟩ := Bool.and_eq_true_iff.mp exam
      have exactMark := List.inj_on_of_nodup_map (marks_idx_unique table js) ht hm (beq_iff_eq.mp same)
      exact exactMark ▸ List.contains_iff_mem.mp inP
    · intro inP
      exact List.any_eq_true.mpr ⟨m,hm,by simp [inP]⟩
  refine ⟨a,?_⟩
  rw [reduced,CNF.eval_append,Bool.and_eq_true_iff]
  refine ⟨globals_hold safe assigned,?_⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨b,used,seen⟩ := List.mem_flatMap.mp hr
  obtain ⟨ns,hns,rfl⟩ := List.mem_map.mp used
  have found := local_full (ns := ns) unique scope full
  have read : ∀ m ∈ localMarks ns ms,Status (localJobs ns ps) a m := by
    intro m hm
    obtain ⟨source,inside⟩ := local_mark_iff.mp hm
    exact (assigned m source).trans ⟨fun h => local_jobs_iff.mpr ⟨h,inside⟩,fun h => (local_jobs_iff.mp h).1⟩
  exact (CNF.eval_eq_true_iff ..).mp (clauses_from_matching (block_scope scope) found read) r seen

theorem satisfiable_reduces {f : Rows} (sat : f.Satisfiable) :
    (reduced (collisions f) (prepared f).1 (prepared f).2).Satisfiable := by
  obtain ⟨ps,full,safe⟩ := source_sat_has_safe_match sat
  rw [← source_left_rows] at full
  exact full_to_reduced List.nodup_range (source_left_rows f |>.symm ▸ catalogue_scope f) full safe

private theorem stitching_of_trials {rows : Names} {table : Rows} {js : List Job} {a : Nat → Bool}
    (unique : rows.Nodup) (scope : InScope (rows.map rowKey) js)
    (accepted : (reduced table (observed table js) (blocks rows js (observed table js))).eval a = true)
    (all : ∀ b ∈ blocks rows js (observed table js),(trial b a).length = b.1.length) :
    let ps := (blocks rows js (observed table js)).flatMap (fun b => trial b a)
    Full (rows.map rowKey) js ps ∧ Safe table ps := by
  let ms := observed table js
  let picks (ns : Names) := trial (oneBlock rows js ms ns) a
  have read (ns : Names) (hn : ns ∈ parts rows js) :
      Full (localLeft rows ns) (localJobs ns js) (picks ns) ∧
        ∀ m ∈ localMarks ns ms,Status (picks ns) a m :=
    completion_recovers_marks (block_scope scope) (local_left_unique unique _)
      block_marks (all _ (List.mem_map_of_mem hn))
  have assembled := stitch_full unique scope (fun ns hn => (read ns hn).1)
  have statuses : ∀ m ∈ ms,Status (stitch (parts rows js) picks) a m := by
    intro m hm
    obtain ⟨ns,hn,inside⟩ := cover_part (js := js) (row_label scope (mark_source hm)).2
    have exactMembership := stitch_mem_iff (fun ns hn => (read ns hn).1.available) hn inside
    exact ((read ns hn).2 m (local_mark_iff.mpr ⟨hm,inside⟩)).trans exactMembership.symm
  rw [reduced,CNF.eval_append,Bool.and_eq_true_iff] at accepted
  have safe := globals_sound assembled statuses accepted.1
  simpa only [stitch,blocks,List.flatMap_map,Function.comp_def,picks,ms] using And.intro assembled safe

theorem all_trials_validate {f : Rows} {a : Nat → Bool} (legal : f.all legalRow = true)
    (accepted : (reduced (collisions f) (prepared f).1 (prepared f).2).eval a = true)
    (all : ∀ b ∈ (prepared f).2,(trial b a).length = b.1.length) :
    f.eval (((prepared f).2.flatMap (fun b => trial b a)).map Prod.fst).contains = true := by
  have scope := source_left_rows f |>.symm ▸ catalogue_scope f
  obtain ⟨full,safe⟩ := stitching_of_trials List.nodup_range scope accepted all
  exact (output_model_iff legal (source_left_rows f ▸ full)).mpr safe

theorem local_trials_of_majority {f : Rows} {a : Nat → Bool} (closed : HasMajority f)
    (accepted : (reduced (collisions f) (prepared f).1 (prepared f).2).eval a = true) :
    ∀ b ∈ (prepared f).2,(trial b a).length = b.1.length := by
  intro b used
  have shape := closed b used
  have check : (clauses b).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    exact (CNF.eval_eq_true_iff ..).mp accepted r
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,used,hr⟩))
  obtain ⟨ns,_,rfl⟩ := List.mem_map.mp used
  have scope := source_left_rows f |>.symm ▸ catalogue_scope f
  exact completion_of_majority block_indices (block_scope scope) (local_left_unique List.nodup_range ns) block_marks shape check

theorem projection_exact_of_majority {f : Rows} (legal : f.all legalRow = true) (closed : HasMajority f) :
    (reduced (collisions f) (prepared f).1 (prepared f).2).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨_a,model⟩ => ⟨_,all_trials_validate legal model (local_trials_of_majority closed model)⟩,
    satisfiable_reduces⟩

theorem validation_failure_barrier {f : Rows} {a : Nat → Bool} (legal : f.all legalRow = true)
    (accepted : (reduced (collisions f) (prepared f).1 (prepared f).2).eval a = true)
    (failed : f.eval (((prepared f).2.flatMap (fun b => trial b a)).map Prod.fst).contains = false) :
    ∃ b ∈ (prepared f).2,¬ MajorityClosed b := by
  classical
  by_contra missing
  have close : HasMajority f := fun b hb => by
    by_contra notClosed
    exact missing ⟨b,hb,notClosed⟩
  exact Bool.false_ne_true (failed.symm.trans (all_trials_validate legal accepted (local_trials_of_majority close accepted)))

theorem solve_projected_sat {f : Rows} {vs : List Nat} (hit : solveProjected f = some (some vs)) :
    f.eval vs.contains = true := by
  unfold solveProjected at hit
  split at hit
  next legal =>
    simp only [decideReduced] at hit
    split at hit
    next =>
      unfold validate at hit
      split at hit
      next pass =>
        have same := Option.some.inj (Option.some.inj hit)
        subst vs
        exact pass
      next => simp at hit
    next => simp at hit
  next => simp at hit

theorem solve_projected_unsat {f : Rows} (hit : solveProjected f = some none) : ¬ f.Satisfiable := by
  intro sat
  have yes := (TwoSAT.solve_eq_true_iff (reduced (collisions f) (prepared f).1 (prepared f).2)).mpr
    ⟨reduced_width _ _ _,satisfiable_reduces sat⟩
  unfold solveProjected at hit
  split at hit
  · simp only [decideReduced,yes,ite_true,validate] at hit
    split at hit <;> simp at hit
  · simp at hit

theorem majority_regions_decide {f : Rows} (legal : f.all legalRow = true) (closed : HasMajority f) :
    (solveProjected f).isSome = true := by
  simp only [solveProjected,legal,ite_true,decideReduced]
  split
  next yes =>
    have sat := (TwoSAT.solve_eq_true_iff _).mp yes
    have model := TwoSAT.eval_assignment_of_satisfiable sat.1 sat.2
    have check := all_trials_validate legal model (local_trials_of_majority closed model)
    simp [validate,outputNames,check]
  next => rfl

#print axioms reduced_width
#print axioms satisfiable_reduces
#print axioms projection_exact_of_majority
#print axioms validation_failure_barrier
#print axioms solve_projected_sat
#print axioms solve_projected_unsat
#print axioms majority_regions_decide

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.PairProjection
