import ResidualBorrowedCoverTwoModes

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)

set_option maxRecDepth 19500
set_option maxHeartbeats 1500000

abbrev Entry := Nat × Option Modes

def modeEntry (q : Query) (ls : Edges) (g : Nat) : Entry :=
  (g,classifyModes (rowsIn ls q.2.1 g).length (jobsIn q ls g))

def modePlan (q : Query) : List Entry :=
  let ls := resourceLabels q
  (groups ls q.2.1).map (modeEntry q ls)

def readOption (e : Entry) (b : Bool) : Option (List Job) :=
  e.2.bind fun m => useMode m b

def readMode (a : Nat → Bool) (e : Entry) : List Job :=
  (readOption e (a e.1)).getD []

def incompatible (table : Rows) (xs ys : List Job) : Bool :=
  xs.any fun a => ys.any (disagrees table a)

def unitDeny (i : Nat) (b : Bool) : Clause' := [(i,!b)]

def pairDeny (i j : Nat) (b c : Bool) : Clause' := [(i,!b),(j,!c)]

def modeUnits (e : Entry) : Rows :=
  ([false,true].filter fun b => (readOption e b).isNone).map (unitDeny e.1)

def modePairs (table : Rows) (e f : Entry) : Rows :=
  (phases.filter fun p =>
    incompatible table ((readOption e p.1).getD []) ((readOption f p.2).getD [])).map
      fun p => pairDeny e.1 f.1 p.1 p.2

def compileModes (table : Rows) (plan : List Entry) : Rows :=
  plan.flatMap modeUnits ++ plan.flatMap fun e => plan.flatMap (modePairs table e)

private theorem unit_deny_false (a : Nat → Bool) (i : Nat) (b : Bool) :
    (unitDeny i b).eval a = false ↔ a i = b := by
  cases bi : a i <;> cases b <;> simp [unitDeny,Clause.eval_cons,Literal.eval,bi]

private theorem pair_deny_false (a : Nat → Bool) (i j : Nat) (b c : Bool) :
    (pairDeny i j b c).eval a = false ↔ a i = b ∧ a j = c := by
  cases fi : a i <;> cases fj : a j <;> cases b <;> cases c <;>
    simp [pairDeny,Clause.eval_cons,Literal.eval,fi,fj]

private theorem phase_mem (b c : Bool) : (b,c) ∈ phases := by
  cases b <;> cases c <;> decide

theorem compile_modes_exact {table : Rows} {plan : List Entry} {a : Nat → Bool} :
    (compileModes table plan).eval a = true ↔
    (∀ e ∈ plan, (readOption e (a e.1)).isSome = true) ∧
      ∀ e ∈ plan, ∀ f ∈ plan, incompatible table (readMode a e) (readMode a f) = false := by
  constructor
  · intro model
    constructor
    · intro e he
      cases hit : readOption e (a e.1) with
      | some xs => rfl
      | none =>
        have unit : unitDeny e.1 (a e.1) ∈ modeUnits e := by
          apply List.mem_map_of_mem
          exact List.mem_filter.mpr ⟨by cases a e.1 <;> decide,by simp [hit]⟩
        have used : unitDeny e.1 (a e.1) ∈ compileModes table plan :=
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,he,unit⟩)
        have yes := (CNF.eval_eq_true_iff ..).mp model _ used
        exact (Bool.false_ne_true (((unit_deny_false a e.1 (a e.1)).mpr rfl).symm.trans yes)).elim
    · intro e he f hf
      apply Bool.eq_false_of_not_eq_true
      intro bad
      have pair : pairDeny e.1 f.1 (a e.1) (a f.1) ∈ modePairs table e f :=
        List.mem_map.mpr ⟨(a e.1,a f.1),List.mem_filter.mpr ⟨phase_mem ..,bad⟩,rfl⟩
      have used : pairDeny e.1 f.1 (a e.1) (a f.1) ∈ compileModes table plan :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,List.mem_flatMap.mpr ⟨f,hf,pair⟩⟩)
      have yes := (CNF.eval_eq_true_iff ..).mp model _ used
      exact Bool.false_ne_true (((pair_deny_false a e.1 f.1 (a e.1) (a f.1)).mpr ⟨rfl,rfl⟩).symm.trans yes)
  · rintro ⟨available,safe⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    apply Bool.eq_true_of_not_eq_false
    intro violated
    rcases List.mem_append.mp hr with localRule | pairRule
    · obtain ⟨e,he,listed⟩ := List.mem_flatMap.mp localRule
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp listed
      have absent := (List.mem_filter.mp hb).2
      have yes := available e he
      rw [(unit_deny_false a e.1 b).mp violated] at yes
      cases readOption e b <;> simp_all
    · obtain ⟨e,he,rest⟩ := List.mem_flatMap.mp pairRule
      obtain ⟨f,hf,listed⟩ := List.mem_flatMap.mp rest
      obtain ⟨⟨b,c⟩,selected,rfl⟩ := List.mem_map.mp listed
      obtain ⟨first,second⟩ := (pair_deny_false a e.1 f.1 b c).mp violated
      have bad := (List.mem_filter.mp selected).2
      have no := safe e he f hf
      unfold readMode at no
      rw [first,second] at no
      exact Bool.false_ne_true (no.symm.trans bad)

theorem compile_modes_width (table : Rows) (plan : List Entry) :
    ∀ r ∈ compileModes table plan,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with near | far
  · obtain ⟨e,_,listed⟩ := List.mem_flatMap.mp near
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp listed
    change 1 ≤ 2
    decide
  · obtain ⟨e,_,rest⟩ := List.mem_flatMap.mp far
    obtain ⟨f,_,listed⟩ := List.mem_flatMap.mp rest
    obtain ⟨bits,_,rfl⟩ := List.mem_map.mp listed
    exact le_rfl

def enabled (plan : List Entry) : Bool := plan.all fun e => e.2.isSome

def assembled (plan : List Entry) (a : Nat → Bool) : List Job := plan.flatMap (readMode a)

private theorem incompatible_of_safe {table : Rows} {xs left right : List Job} (safe : Safe table xs)
    (subL : left ⊆ xs) (subR : right ⊆ xs) : incompatible table left right = false := by
  apply Bool.eq_false_of_not_eq_true
  intro bad
  obtain ⟨x,xHere,row⟩ := List.any_eq_true.mp bad
  obtain ⟨y,yHere,edge⟩ := List.any_eq_true.mp row
  have gates := Bool.and_eq_true_iff.mp edge
  have apart := bne_iff_ne.mp (Bool.and_eq_true_iff.mp gates.1).1
  exact Bool.false_ne_true ((safe x (subL xHere) y (subR yHere) apart).symm.trans gates.2)

private theorem active_local_result {q : Query} {ls : Edges} {g : Nat} {a : Nat → Bool}
    (avail : (readOption (modeEntry q ls g) (a g)).isSome = true) :
    Full (keysIn q ls g) (jobsIn q ls g) (readMode a (modeEntry q ls g)) := by
  cases summary : classifyModes (rowsIn ls q.2.1 g).length (jobsIn q ls g) with
  | none => simp [modeEntry,readOption,summary] at avail
  | some m =>
    have called : (useMode m (a g)).isSome = true := by
      simpa [modeEntry,readOption,summary] using avail
    cases chosen : useMode m (a g) with
    | none => simp [chosen] at called
    | some xs =>
      have read : readMode a (modeEntry q ls g) = xs := by
        simp [readMode,modeEntry,readOption,summary,chosen]
      rw [read]
      exact modes_sound (by simpa only [keys_count] using summary) chosen

theorem mode_model_lifts {q : Query} (unique : q.2.1.Nodup)
    (scope : InScope (q.2.1.map rowKey) q.2.2) {a : Nat → Bool}
    (model : (compileModes q.1 (modePlan q)).eval a = true) :
    Full (q.2.1.map rowKey) q.2.2 (assembled (modePlan q) a) ∧
      Safe q.1 (assembled (modePlan q) a) := by
  let ls := resourceLabels q
  let picks := fun g => readMode a (modeEntry q ls g)
  obtain ⟨each,cross⟩ := compile_modes_exact.mp model
  have witnessFor (g : Nat) (hg : g ∈ groups ls q.2.1) :
      Full (keysIn q ls g) (jobsIn q ls g) (picks g) :=
    active_local_result (each (modeEntry q ls g) (List.mem_map_of_mem hg))
  let noDenials : Query := ([],q.2)
  have relaxed := (glue (q := noDenials) unique scope (picks := picks) fun g hg =>
    ⟨witnessFor g hg,by intro x hx y hy apart; simp [noDenials,clash]⟩).1
  change Full (q.2.1.map rowKey) q.2.2 ((groups ls q.2.1).flatMap picks) at relaxed
  have full : Full (q.2.1.map rowKey) q.2.2 (assembled (modePlan q) a) := by
    simpa only [assembled,modePlan,List.flatMap_map,Function.comp_def,ls,picks] using relaxed
  refine ⟨full,?_⟩
  intro x hx y hy apart
  apply Bool.eq_false_of_not_eq_true
  intro clashXY
  have slots : rightKey x ≠ rightKey y := fun eq =>
    apart (congrArg leftKey (List.inj_on_of_nodup_map full.rightUnique hx hy eq))
  obtain ⟨e,he,xNear⟩ := List.mem_flatMap.mp hx
  obtain ⟨f,hf,yNear⟩ := List.mem_flatMap.mp hy
  have bad : disagrees q.1 x y = true := by simp [disagrees,apart,slots,clashXY]
  have yes : incompatible q.1 (readMode a e) (readMode a f) = true :=
    List.any_eq_true.mpr ⟨x,xNear,List.any_eq_true.mpr ⟨y,yNear,bad⟩⟩
  exact Bool.false_ne_true ((cross e he f hf).symm.trans yes)

theorem mode_plan_complete {q : Query} (unique : q.2.1.Nodup)
    (scope : InScope (q.2.1.map rowKey) q.2.2) (ready : enabled (modePlan q) = true)
    {xs : List Job} (full : Full (q.2.1.map rowKey) q.2.2 xs) (safe : Safe q.1 xs) :
    (compileModes q.1 (modePlan q)).Satisfiable := by
  classical
  let ls := resourceLabels q
  have covered (g : Nat) (hg : g ∈ groups ls q.2.1) :
      ∃ b picked, readOption (modeEntry q ls g) b = some picked ∧
        SameJobs picked (localJobs (rowsIn ls q.2.1 g) xs) := by
    have good : (modeEntry q ls g).2.isSome = true :=
      List.all_eq_true.mp ready _ (List.mem_map_of_mem hg)
    cases summary : classifyModes (rowsIn ls q.2.1 g).length (jobsIn q ls g) with
    | none => simp [modeEntry,summary] at good
    | some m =>
      have part : Full (keysIn q ls g) (jobsIn q ls g) (localJobs (rowsIn ls q.2.1 g) xs) :=
        local_full unique scope full
      have tags := jobs_in_scope scope ls g
      obtain ⟨b,picked,chosen,same⟩ := modes_cover tags (by simpa only [keys_count] using summary) part
      exact ⟨b,picked,by simp [modeEntry,readOption,summary,chosen],same⟩
  let a (g : Nat) : Bool := if h : g ∈ groups ls q.2.1 then Classical.choose (covered g h) else false
  have use (e : Entry) (he : e ∈ modePlan q) :
      ∃ picked, readOption e (a e.1) = some picked ∧ picked ⊆ xs := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
    have own : g ∈ groups ls q.2.1 := hg
    have eq : a g = Classical.choose (covered g hg) := by simp only [a,dite_eq_left own]
    obtain ⟨picked,read,same⟩ := Classical.choose_spec (covered g hg)
    exact ⟨picked,by simpa only [modeEntry,eq] using read,
      fun j hj => (local_jobs_iff.mp ((same j).mp hj)).1⟩
  have subset (e : Entry) (he : e ∈ modePlan q) : readMode a e ⊆ xs := by
    obtain ⟨picked,read,sub⟩ := use e he
    simpa [readMode,read] using sub
  refine ⟨a,compile_modes_exact.mpr ⟨?_,?_⟩⟩
  · intro e he
    obtain ⟨_,read,_⟩ := use e he
    simp [read]
  · intro e he f hf
    exact incompatible_of_safe safe (subset e he) (subset f hf)

def decideModes (table : Rows) (plan : List Entry) : Verdict :=
  if enabled plan then
    let g := compileModes table plan
    if TwoSAT.solve g then some (some ((assembled plan (TwoSAT.assignment g)).map Prod.fst))
    else some none
  else none

def runModes (q : Query) : Verdict := decideModes q.1 (modePlan q)

theorem modes_decide_when_enabled {q : Query} (ready : enabled (modePlan q) = true) :
    (runModes q).isSome = true := by
  unfold runModes decideModes
  simp only [ready,ite_true]
  split <;> rfl

theorem run_modes_sat {q : Query} (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    {values : List Nat} (hit : runModes q = some (some values)) :
    ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs ∧ xs.map Prod.fst = values := by
  unfold runModes decideModes at hit
  split at hit
  next ready =>
    dsimp only [] at hit
    split at hit
    next yes =>
      have sat := (TwoSAT.solve_eq_true_iff _).mp yes
      have model := TwoSAT.eval_assignment_of_satisfiable sat.1 sat.2
      have lifted := mode_model_lifts unique scope model
      exact ⟨_,lifted.1,lifted.2,Option.some.inj (Option.some.inj hit)⟩
    next => cases hit
  next => cases hit

theorem run_modes_unsat {q : Query} (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    (hit : runModes q = some none) :
    ¬ ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs := by
  rintro ⟨xs,full,safe⟩
  unfold runModes decideModes at hit
  split at hit
  next ready =>
    dsimp only [] at hit
    have good := mode_plan_complete unique scope ready full safe
    have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨compile_modes_width q.1 (modePlan q),good⟩
    simp only [yes,ite_true,Option.some.injEq,reduceCtorEq] at hit
  next => cases hit

def runWithModes (q : Query) : Verdict :=
  match runModes q with
  | some v => some v
  | none => runScreened q

theorem with_modes_sat {q : Query} (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    {values : List Nat} (hit : runWithModes q = some (some values)) :
    ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs ∧ xs.map Prod.fst = values := by
  unfold runWithModes at hit
  split at hit
  next v found => exact run_modes_sat unique scope (found.trans hit)
  next => exact screened_sat unique scope hit

theorem with_modes_unsat {q : Query} (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    (hit : runWithModes q = some none) :
    ¬ ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs := by
  unfold runWithModes at hit
  split at hit
  next v found => exact run_modes_unsat unique scope (found.trans hit)
  next => exact screened_unsat unique scope hit

def solveTwoModes (f : Rows) : Verdict :=
  if f.all legalRow then
    runWithModes (collisions f,(List.range (domains f).length,NeighborhoodCut.normalized f))
  else none

private theorem source_sub (f : Rows) : NeighborhoodCut.normalized f ⊆ catalogue f :=
  (iterate_cut_sublist (collisions f) (domains f).length (catalogue f) (catalogue f).length).subset

private theorem source_scope (f : Rows) :
    InScope ((List.range (domains f).length).map rowKey) (NeighborhoodCut.normalized f) := by
  rw [source_left_rows]
  exact fun j hj => catalogue_scope f j (source_sub f hj)

theorem solve_two_modes_sat {f : Rows} {values : List Nat}
    (hit : solveTwoModes f = some (some values)) : f.eval values.contains = true := by
  unfold solveTwoModes at hit
  split at hit
  next legal =>
    obtain ⟨xs,full,safe,rfl⟩ := with_modes_sat List.nodup_range (source_scope f) hit
    rw [source_left_rows] at full
    have original : Full (leftRows f) (catalogue f) xs :=
      ⟨fun _ h => source_sub f (full.available h),full.leftUnique,full.rightUnique,full.count⟩
    exact (output_model_iff legal original).mpr safe
  next => cases hit

theorem solve_two_modes_unsat {f : Rows}
    (hit : solveTwoModes f = some none) : ¬ f.Satisfiable := by
  unfold solveTwoModes at hit
  split at hit
  next =>
    intro sat
    obtain ⟨xs,full,safe⟩ := source_sat_has_safe_match sat
    have reduced : Full (leftRows f) (NeighborhoodCut.normalized f) xs := by
      simpa only [NeighborhoodCut.normalized,left_count] using close_preserves (catalogue_scope f) full safe
    rw [← source_left_rows] at reduced
    exact with_modes_unsat List.nodup_range (source_scope f) hit ⟨xs,reduced,safe⟩
  next => cases hit

#print axioms compile_modes_exact
#print axioms compile_modes_width
#print axioms mode_model_lifts
#print axioms mode_plan_complete
#print axioms modes_decide_when_enabled
#print axioms run_modes_sat
#print axioms run_modes_unsat
#print axioms solve_two_modes_sat
#print axioms solve_two_modes_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes
