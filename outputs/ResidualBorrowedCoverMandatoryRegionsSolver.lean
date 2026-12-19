import ResidualBorrowedCoverMandatoryRegions

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.PairProjection.Mandatory

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1450000

def required (bs : List Block) (live : Marks) : Marks := bs.flatMap fun b => flags b live

def allowedBy (table : Rows) (forced : Marks) (m : Mark) : Bool :=
  !(forced.any fun t => disagrees table t.1 m.1)

def push (table : Rows) (bs : List Block) (live : Marks) : Marks :=
  live.filter (allowedBy table (required bs live))

def settle (table : Rows) (bs : List Block) (ms : Marks) : Marks :=
  (push table bs)^[ms.length] ms

def anyConflict (table : Rows) (ms : Marks) : Bool :=
  ms.any fun a => ms.any fun b => disagrees table a.1 b.1

def possibleEvery (bs : List Block) (live : Marks) : Bool :=
  bs.all fun b => feasible (restrictBlock b live) []

def markedTrue (ms : Marks) (v : Nat) : Bool := (ms.map Prod.snd).contains v

def modelNames (bs : List Block) (ms : Marks) : List Nat :=
  (bs.flatMap (fun b => trial b (markedTrue ms))).map Prod.fst

def finish (f : Rows) (bs : List Block) (live : Marks) : Verdict :=
  if possibleEvery bs live then validate f (modelNames bs (required bs live)) else some none

def solveMandatory (f : Rows) : Verdict :=
  if f.all legalRow then
    let p := prepared f
    let table := collisions f
    finish f p.2 (settle table p.2 p.1)
  else none

def HasIntersection (f : Rows) : Prop := ∀ b ∈ (prepared f).2,IntersectionClosed b

theorem push_sublist (table : Rows) (bs : List Block) (live : Marks) :
    (push table bs live).Sublist live := List.filter_sublist

private theorem stable_with_fuel (table : Rows) (bs : List Block) (live : Marks) (fuel : Nat)
    (enough : live.length ≤ fuel) :
    push table bs ((push table bs)^[fuel] live) = (push table bs)^[fuel] live := by
  induction fuel generalizing live with
  | zero =>
    have empty : live = [] := List.length_eq_zero_iff.mp (by omega)
    simp [push,empty]
  | succ k ih =>
    by_cases same : push table bs live = live
    · simpa [Function.iterate_fixed same] using same
    · have shorter : (push table bs live).length < live.length :=
        Nat.lt_of_not_ge fun h => same ((push_sublist ..).eq_of_length_le h)
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem settle_fixed (table : Rows) (bs : List Block) (ms : Marks) :
    push table bs (settle table bs ms) = settle table bs ms :=
  stable_with_fuel table bs ms ms.length le_rfl

private theorem global_force {rows : Names} {table : Rows} {js ps : List Job} {live : Marks}
    (unique : rows.Nodup) (scope : InScope (rows.map rowKey) js) (full : Full (rows.map rowKey) js ps)
    (passes : ∀ m ∈ observed table js,m.1 ∈ ps → m ∈ live) :
    ∀ m ∈ required (blocks rows js (observed table js)) live,m.1 ∈ ps := by
  intro m hm
  obtain ⟨b,fromB,seen⟩ := List.mem_flatMap.mp hm
  obtain ⟨ns,_,rfl⟩ := List.mem_map.mp fromB
  have loc := local_full (ns := ns) unique scope full
  have fits : Full (localLeft rows ns) (restrictBlock (oneBlock rows js (observed table js) ns) live).2.1
      (localJobs ns ps) := by
    refine (restricted_full_iff (b := oneBlock rows js (observed table js) ns) (live := live)).mpr ⟨loc,?_⟩
    intro t ht hp
    exact passes t (local_mark_iff.mp ht).1 (local_jobs_iff.mp hp).1
  have must := (forced_exact (restriction_scope (block_scope scope) live) (forced_sub seen)).mp seen _ fits
  exact (local_jobs_iff.mp must).1

private theorem propagate_keeps {rows : Names} {table : Rows} {js ps : List Job} {live : Marks}
    (unique : rows.Nodup) (scope : InScope (rows.map rowKey) js) (full : Full (rows.map rowKey) js ps)
    (safe : Safe table ps) (passes : ∀ m ∈ observed table js,m.1 ∈ ps → m ∈ live) :
    ∀ m ∈ observed table js,m.1 ∈ ps → m ∈ push table (blocks rows js (observed table js)) live := by
  intro m hm selected
  refine List.mem_filter.mpr ⟨passes m hm selected,?_⟩
  unfold allowedBy
  apply Bool.eq_true_of_not_eq_false
  intro no
  have someHit : ((required (blocks rows js (observed table js)) live).any fun t => disagrees table t.1 m.1) = true :=
    by simpa using no
  obtain ⟨t,ht,block⟩ := List.any_eq_true.mp someHit
  have picked := global_force unique scope full passes t ht
  have apart : leftKey t.1 ≠ leftKey m.1 :=
    bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp block).1).1
  have hit := (Bool.and_eq_true_iff.mp block).2
  exact Bool.false_ne_true ((safe _ picked _ selected apart).symm.trans hit)

theorem settled_keeps_model {rows : Names} {table : Rows} {js ps : List Job}
    (unique : rows.Nodup) (scope : InScope (rows.map rowKey) js) (full : Full (rows.map rowKey) js ps)
    (safe : Safe table ps) :
    ∀ m ∈ observed table js,m.1 ∈ ps → m ∈ settle table (blocks rows js (observed table js)) (observed table js) := by
  let ms := observed table js
  let bs := blocks rows js ms
  have replay (n : Nat) : ∀ m ∈ ms,m.1 ∈ ps → m ∈ (push table bs)^[n] ms := by
    induction n with
    | zero => exact fun _ hm _ => hm
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact propagate_keeps unique scope full safe ih
  exact replay ms.length

private theorem survivors_allows_full {rows : Names} {table : Rows} {js ps : List Job} {live : Marks}
    (unique : rows.Nodup) (scope : InScope (rows.map rowKey) js) (full : Full (rows.map rowKey) js ps)
    (passes : ∀ m ∈ observed table js,m.1 ∈ ps → m ∈ live) :
    possibleEvery (blocks rows js (observed table js)) live = true := by
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨ns,_,rfl⟩ := List.mem_map.mp hb
  have loc := local_full (ns := ns) unique scope full
  have fits : Full (localLeft rows ns) (restrictBlock (oneBlock rows js (observed table js) ns) live).2.1
      (localJobs ns ps) := by
    refine (restricted_full_iff (b := oneBlock rows js (observed table js) ns) (live := live)).mpr ⟨loc,?_⟩
    intro t ht hp
    exact passes t (local_mark_iff.mp ht).1 (local_jobs_iff.mp hp).1
  exact (empty_feasible (restriction_scope (block_scope scope) live)).mpr ⟨_,fits⟩

theorem stable_no_conflict {table : Rows} {bs : List Block} {live : Marks}
    (scope : ∀ b ∈ bs,Scoped b) (fixed : push table bs live = live)
    (can : possibleEvery bs live = true) : anyConflict table (required bs live) = false := by
  have canUse {m : Mark} (hm : m ∈ required bs live) : m ∈ live := by
    obtain ⟨b,hb,isForced⟩ := List.mem_flatMap.mp hm
    have coreScope := restriction_scope (scope b hb) live
    have available := List.all_eq_true.mp can b hb
    obtain ⟨ps,full⟩ := (empty_feasible coreScope).mp available
    have inPick := (forced_exact coreScope (forced_sub isForced)).mp isForced _ full
    exact ((restricted_full_iff (b := b) (live := live)).mp full).2 m (forced_sub (b := restrictBlock b live) isForced) inPick
  apply Bool.eq_false_of_not_eq_true
  intro wrong
  obtain ⟨a,ha,bad⟩ := List.any_eq_true.mp wrong
  obtain ⟨b,hb,incompatible⟩ := List.any_eq_true.mp bad
  have survives : b ∈ push table bs live := fixed.symm ▸ canUse hb
  have permit := (List.mem_filter.mp survives).2
  have denied : ((required bs live).any fun t => disagrees table t.1 b.1) = true :=
    List.any_eq_true.mpr ⟨a,ha,incompatible⟩
  simp [allowedBy,denied] at permit

private theorem force_mark_origin {rows : Names} {table : Rows} {js : List Job} {live : Marks} {m : Mark}
    (h : m ∈ required (blocks rows js (observed table js)) live) :
    m ∈ observed table js := by
  obtain ⟨b,hb,which⟩ := List.mem_flatMap.mp h
  obtain ⟨ns,_,rfl⟩ := List.mem_map.mp hb
  exact (local_mark_iff.mp (forced_sub which)).1

private theorem local_force_eq {rows ns : Names} {table : Rows} {js : List Job} {live : Marks} {m : Mark}
    (hn : ns ∈ parts rows js) (hm : m ∈ localMarks ns (observed table js)) :
    markedTrue (required (blocks rows js (observed table js)) live) m.2 =
      (flags (oneBlock rows js (observed table js) ns) live).contains m := by
  apply Bool.eq_iff_iff.mpr
  simp only [markedTrue,List.contains_iff_mem]
  constructor
  · intro picked
    obtain ⟨t,ht,sameId⟩ := List.mem_map.mp picked
    have same : t = m := List.inj_on_of_nodup_map (marks_idx_unique table js)
      (force_mark_origin ht) (local_mark_iff.mp hm).1 sameId
    subst t
    obtain ⟨b,hb,used⟩ := List.mem_flatMap.mp ht
    obtain ⟨other,otherIn,rfl⟩ := List.mem_map.mp hb
    have there : rowNo m.1 ∈ other := (local_mark_iff.mp (forced_sub used)).2
    have here := (local_mark_iff.mp hm).2
    exact (part_agrees otherIn hn there here) ▸ used
  · intro forcedHere
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem hn,forcedHere⟩)

private theorem global_clauses_from_no_conflict {rows : Names} {table : Rows} {js : List Job} {live : Marks}
    (ok : anyConflict table (required (blocks rows js (observed table js)) live) = false) :
    (globalClauses table (observed table js)).eval (markedTrue (required (blocks rows js (observed table js)) live)) = true := by
  let forced := required (blocks rows js (observed table js)) live
  have marked {m : Mark} (seen : m ∈ observed table js) (on : markedTrue forced m.2 = true) : m ∈ forced := by
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp on)
    have same := List.inj_on_of_nodup_map (marks_idx_unique table js) (force_mark_origin ht) seen eq
    exact same ▸ ht
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨x,hx,rest⟩ := List.mem_flatMap.mp hr
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp rest
  obtain ⟨hy',bad⟩ := List.mem_filter.mp hy
  apply Bool.eq_true_of_not_eq_false
  intro fails
  have a := marked hx ((Clause.eval_eq_false_iff ..).mp fails (x.2,false) (by simp [pairDenial]))
  have b := marked hy' ((Clause.eval_eq_false_iff ..).mp fails (y.2,false) (by simp [pairDenial]))
  have hit : anyConflict table forced = true :=
    List.any_eq_true.mpr ⟨x,a,List.any_eq_true.mpr ⟨y,b,bad⟩⟩
  exact Bool.false_ne_true (ok.symm.trans hit)

private theorem complete_trials {f : Rows} {live : Marks}
    (closed : HasIntersection f) (can : possibleEvery (prepared f).2 live = true) :
    let must := required (prepared f).2 live
    ∀ b ∈ (prepared f).2,(trial b (markedTrue must)).length = b.1.length := by
  dsimp only
  intro b hb
  have closedB := closed b hb
  have canB := List.all_eq_true.mp can b hb
  obtain ⟨ns,hn,rfl⟩ := List.mem_map.mp hb
  let area := oneBlock (List.range (domains f).length) (catalogue f) (observed (collisions f) (catalogue f)) ns
  have scope := block_scope (source_left_rows f |>.symm ▸ catalogue_scope f) (ns := ns)
    (ms := observed (collisions f) (catalogue f))
  have least := mandatory_fiber (restriction_scope scope live) (intersection_restriction closedB live) canB
  have coincidence :
      restrictTo area (markedTrue (required (prepared f).2 live)) =
        (fun i : Fin (restrictBlock area live).2.2.length => (forced (restrictBlock area live)).contains
          ((restrictBlock area live).2.2[i.val])) := by
    funext i
    exact local_force_eq hn (List.getElem_mem (l := area.2.2) i.isLt)
  have complete : restrictTo area (markedTrue (required (prepared f).2 live)) ∈ Fiber area := by
    rw [coincidence]
    obtain ⟨ps,exact,reading⟩ := least
    exact ⟨ps,(restricted_full_iff.mp exact).1,reading⟩
  exact completion_from_fiber scope complete

private theorem complete_model {f : Rows} {live : Marks} (legal : f.all legalRow = true)
    (closed : HasIntersection f) (can : possibleEvery (prepared f).2 live = true)
    (no : anyConflict (collisions f) (required (prepared f).2 live) = false) :
    f.eval (modelNames (prepared f).2 (required (prepared f).2 live)).contains = true := by
  let must := required (prepared f).2 live
  let a := markedTrue must
  have trials := complete_trials closed can
  have compiled : (reduced (collisions f) (prepared f).1 (prepared f).2).eval a = true := by
    rw [reduced,CNF.eval_append,Bool.and_eq_true_iff]
    refine ⟨global_clauses_from_no_conflict no,?_⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨b,hb,used⟩ := List.mem_flatMap.mp hr
    have solved := trials b hb
    obtain ⟨ns,_,rfl⟩ := List.mem_map.mp hb
    have scope := block_scope (source_left_rows f |>.symm ▸ catalogue_scope f) (ns := ns)
      (ms := observed (collisions f) (catalogue f))
    have unique := local_left_unique (rows := List.range (domains f).length) List.nodup_range ns
    have ⟨full,read⟩ := completion_recovers_marks scope unique block_marks solved
    exact (CNF.eval_eq_true_iff ..).mp (clauses_from_matching scope full read) r used
  exact all_trials_validate legal compiled trials

theorem solve_mandatory_sat {f : Rows} {vs : List Nat} (hit : solveMandatory f = some (some vs)) :
    f.eval vs.contains = true := by
  unfold solveMandatory at hit
  split at hit
  next =>
    simp only [finish] at hit
    split at hit
    next =>
      unfold validate at hit
      split at hit
      next good =>
        have eq := Option.some.inj (Option.some.inj hit)
        subst vs
        exact good
      next => simp at hit
    next => simp at hit
  next => simp at hit

theorem solve_mandatory_unsat {f : Rows} (hit : solveMandatory f = some none) : ¬ f.Satisfiable := by
  intro sat
  obtain ⟨ps,full,safe⟩ := source_sat_has_safe_match sat
  rw [← source_left_rows] at full
  have scope := source_left_rows f |>.symm ▸ catalogue_scope f
  have retained := settled_keeps_model List.nodup_range scope full safe
  have can : possibleEvery (prepared f).2 (settle (collisions f) (prepared f).2 (prepared f).1) = true :=
    survivors_allows_full List.nodup_range scope full retained
  unfold solveMandatory at hit
  split at hit
  next =>
    simp only [finish] at hit
    rw [ite_eq_left can] at hit
    unfold validate at hit
    split at hit <;> simp at hit
  next => simp at hit

theorem intersection_regions_decide {f : Rows} (legal : f.all legalRow = true) (closed : HasIntersection f) :
    (solveMandatory f).isSome = true := by
  simp only [solveMandatory,legal,ite_true,finish]
  split
  next can =>
    have scope : ∀ b ∈ (prepared f).2,Scoped b := by
      intro b hb
      obtain ⟨ns,_,rfl⟩ := List.mem_map.mp hb
      exact block_scope (source_left_rows f |>.symm ▸ catalogue_scope f)
    have quiet := stable_no_conflict scope (settle_fixed (collisions f) (prepared f).2 (prepared f).1) can
    have checked := complete_model legal closed can quiet
    simp [validate,checked]
  next => rfl

#print axioms settle_fixed
#print axioms stable_no_conflict
#print axioms settled_keeps_model
#print axioms solve_mandatory_sat
#print axioms solve_mandatory_unsat
#print axioms intersection_regions_decide

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.PairProjection.Mandatory
