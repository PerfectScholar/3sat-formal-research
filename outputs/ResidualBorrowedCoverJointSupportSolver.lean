import ResidualBorrowedCoverJointSupport

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup representative)

set_option maxRecDepth 19500
set_option maxHeartbeats 1350000

private theorem key_inj : Function.Injective rowKey := by
  intro a b eq
  simpa [rowKey] using eq

private theorem left_unchanged (color : Nat → Nat) (xs : List Indexed) :
    ((xs.map (rename color)).map leftKey) = ((xs.map Prod.fst).map leftKey) := by
  simp only [List.map_map,Function.comp_def,rename,rekey,leftKey]

private theorem lift_selection {A B : Type} (f : A → B) {ground : List A} {ys : List B}
    (sub : ys ⊆ ground.map f) : ∃ xs ⊆ ground, xs.map f = ys := by
  induction ys with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons y ys ih =>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (sub (List.mem_cons_self ..))
    obtain ⟨xs,inside,read⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    exact ⟨a :: xs,fun _ h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ ha) (fun h => inside h),
      by rw [List.map_cons,read]⟩

private theorem original_member {live : List Job} {a : Indexed} (ha : a ∈ live.zipIdx) :
    a.1 ∈ live := by
  rw [← List.zipIdx_map_fst 0 live]
  exact List.mem_map_of_mem ha

private theorem supported_pair_kind {left : List Clause'} {table : Rows} {live ys : List Job}
    (unique : left.Nodup) (scope : InScope left live) (full : Full left live ys)
    {a b : Job} (ha : a ∈ ys) (hb : b ∈ ys) (cross : leftKey a ≠ leftKey b) :
    kind table left.length live a b = some (blocked table a b) := by
  have possible := (co_supports_exact unique scope (full.available ha) (full.available hb) cross).mpr
    ⟨ys,full,ha,hb⟩
  have separate : rightKey a ≠ rightKey b :=
    fun eq => cross (congrArg leftKey (List.inj_on_of_nodup_map full.rightUnique ha hb eq))
  simp [kind,cross,separate,possible]

def color (table : Rows) (count : Nat) (live : List Job) : Nat → Nat :=
  lookup (classes ((table,count),live))

theorem forward_joint {left : List Clause'} {table : Rows} {live : List Job} {xs : List Indexed}
    (unique : left.Nodup) (scope : InScope left live)
    (gate : accepts ((table,left.length),live) (classes ((table,left.length),live))
      (details ((table,left.length),live)) = true)
    (sub : xs ⊆ live.zipIdx) (full : Full left live (xs.map Prod.fst)) (safe : Safe table (xs.map Prod.fst)) :
    Full left (live.zipIdx.map (rename (color table left.length live)))
      (xs.map (rename (color table left.length live))) := by
  refine ⟨List.map_subset _ sub,by rw [left_unchanged]; exact full.leftUnique,?_,by simpa using full.count⟩
  have rows : (xs.map (fun a => leftKey a.1)).Nodup := by
    simpa only [List.map_map,Function.comp_def] using full.leftUnique
  rw [List.map_map]
  apply (List.nodup_map_iff_inj_on (List.Nodup.of_map _ rows)).mpr
  intro a ha b hb equal
  by_contra distinct
  have cross : leftKey a.1 ≠ leftKey b.1 :=
    fun eq => distinct (List.inj_on_of_nodup_map rows ha hb eq)
  have hereA : a.1 ∈ xs.map Prod.fst := List.mem_map_of_mem ha
  have hereB : b.1 ∈ xs.map Prod.fst := List.mem_map_of_mem hb
  have oldRight : rightKey a.1 ≠ rightKey b.1 :=
    fun eq => cross (congrArg leftKey (List.inj_on_of_nodup_map full.rightUnique hereA hereB eq))
  have legalPair : blocked table a.1 b.1 = false := by
    apply Bool.eq_false_of_not_eq_true
    rintro bad
    rcases (blocked_iff.mp bad).2 with resources | deny
    · exact oldRight resources
    · exact Bool.false_ne_true ((safe _ hereA _ hereB cross).symm.trans deny)
  have tags : kind table left.length live a.1 b.1 = some false := by
    simpa only [legalPair] using supported_pair_kind (table := table) unique scope full hereA hereB cross
  have shared := separate_supported_pair gate (sub ha) (sub hb) distinct tags
    (jointly_supports_safe unique scope full safe hereA hereB cross)
  exact shared (key_inj equal)

theorem backward_joint {left : List Clause'} {table : Rows} {live : List Job} {xs : List Indexed}
    (unique : left.Nodup) (scope : InScope left live)
    (sub : xs ⊆ live.zipIdx)
    (full : Full left (live.zipIdx.map (rename (color table left.length live))) (xs.map (rename (color table left.length live)))) :
    Full left live (xs.map Prod.fst) ∧ Safe table (xs.map Prod.fst) := by
  have leftN : ((xs.map Prod.fst).map leftKey).Nodup := by
    rw [← left_unchanged (color table left.length live)]
    exact full.leftUnique
  have rows : (xs.map (fun a => leftKey a.1)).Nodup := by
    simpa only [List.map_map,Function.comp_def] using leftN
  have resources : (xs.map (fun a => rightKey (rename (color table left.length live) a))).Nodup := by
    simpa only [List.map_map,Function.comp_def] using full.rightUnique
  have before : Full left live (xs.map Prod.fst) := by
    refine ⟨?_,leftN,?_,by simpa using full.count⟩
    · intro j hj
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
      exact original_member (sub ha)
    · rw [List.map_map]
      apply (List.nodup_map_iff_inj_on (List.Nodup.of_map _ rows)).mpr
      intro a ha b hb rightEq
      by_contra distinct
      have cross : leftKey a.1 ≠ leftKey b.1 :=
        fun eq => distinct (List.inj_on_of_nodup_map rows ha hb eq)
      have forcing : kind table left.length live a.1 b.1 = some true := by
        change rightKey a.1 = rightKey b.1 at rightEq
        simp [kind,cross,rightEq]
      have same := link_from_kind (sub ha) (sub hb) forcing
      exact distinct (List.inj_on_of_nodup_map resources ha hb (congrArg rowKey same))
  refine ⟨before,?_⟩
  intro x hx y hy cross
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  apply Bool.eq_false_of_not_eq_true
  intro deny
  have tags := supported_pair_kind (table := table) unique scope before hx hy cross
  have denial : blocked table a.1 b.1 = true := blocked_iff.mpr ⟨cross,Or.inr deny⟩
  have merge : kind table left.length live a.1 b.1 = some true := by
    simpa only [denial] using tags
  have shared := link_from_kind (sub ha) (sub hb) merge
  exact cross (congrArg (fun j : Indexed => leftKey j.1)
    (List.inj_on_of_nodup_map resources ha hb (congrArg rowKey shared)))

theorem joint_matching_equiv {left : List Clause'} {table : Rows} {live : List Job} 
    (unique : left.Nodup) (scope : InScope left live)
    (gate : accepts ((table,left.length),live) (classes ((table,left.length),live))
      (details ((table,left.length),live)) = true) :
    (∃ ys, Full left (live.zipIdx.map (rename (color table left.length live))) ys) ↔
      ∃ xs, Full left live xs ∧ Safe table xs := by
  constructor
  · rintro ⟨ys,full⟩
    obtain ⟨xs,sub,rfl⟩ := lift_selection _ full.available
    exact ⟨_,backward_joint unique scope sub full⟩
  · rintro ⟨ys,full,safe⟩
    have image : live.zipIdx.map Prod.fst = live := List.zipIdx_map_fst ..
    obtain ⟨xs,sub,rfl⟩ := lift_selection Prod.fst (image.symm ▸ full.available)
    exact ⟨_,forward_joint unique scope gate sub full safe⟩

def decideJoint (q : Request) (ds : List Detail) (labels : Edges) : Verdict :=
  if accepts q labels ds then
    let picked := maximum (recolored labels q.2.zipIdx)
    if picked.length == q.1.2 then some (some (picked.map Prod.fst)) else some none
  else none

def runJoint (q : Request) : Verdict :=
  let ds := details q
  decideJoint q ds (aliases (joined (ds.map Prod.fst)))

theorem joint_recognition (q : Request) :
    (runJoint q).isSome = true ↔ accepts q (classes q) (details q) = true := by
  unfold runJoint decideJoint classes
  dsimp only []
  split
  next pass => split <;> simp [pass]
  next fail => simp [fail]

theorem covers_pair_support (q : Request) (prior : (run q).isSome = true) :
    (runJoint q).isSome = true :=
  (joint_recognition q).mpr (prior_check_implies_acceptance
    (checked_exact.mpr ((run_exact_gate q).mp prior)))

theorem joint_sat {left : List Clause'} {table : Rows} {live : List Job} {values : List Nat}
    (unique : left.Nodup) (scope : InScope left live)
    (hit : runJoint ((table,left.length),live) = some (some values)) :
    ∃ xs, Full left live xs ∧ Safe table xs ∧ xs.map Prod.fst = values := by
  let ds := details ((table,left.length),live)
  let labels := classes ((table,left.length),live)
  let board := recolored labels live.zipIdx
  change decideJoint ((table,left.length),live) ds labels = _ at hit
  unfold decideJoint at hit
  split at hit
  next pass =>
    dsimp only [] at hit
    split at hit
    next count =>
      have f : Full left board (maximum board) := ⟨maximum_available,maximum_left _,maximum_right _,
        beq_iff_eq.mp count⟩
      obtain ⟨xs,sub,image⟩ := lift_selection (rename (lookup labels)) f.available
      have back := backward_joint unique scope sub (image.symm ▸ f)
      refine ⟨_,back.1,back.2,?_⟩
      rw [← Option.some.inj (Option.some.inj hit),← image]
      simp [rename,rekey,List.map_map,Function.comp_def]
    next => cases hit
  next => cases hit

theorem joint_unsat {left : List Clause'} {table : Rows} {live : List Job}
    (unique : left.Nodup) (scope : InScope left live)
    (hit : runJoint ((table,left.length),live) = some none) :
    ¬ ∃ xs, Full left live xs ∧ Safe table xs := by
  let ds := details ((table,left.length),live)
  let labels := classes ((table,left.length),live)
  change decideJoint ((table,left.length),live) ds labels = _ at hit
  unfold decideJoint at hit
  split at hit
  next pass =>
    dsimp only [] at hit
    split at hit
    next => cases hit
    next refused =>
      intro sat
      have scope' : InScope left (recolored labels live.zipIdx) := by
        intro j hj
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
        exact scope a.1 (original_member ha)
      exact refused ((reaches_exact scope').mpr
        ((joint_matching_equiv unique scope pass).mpr sat))
  next => cases hit

def solveJoint (f : Rows) : Verdict :=
  if f.all legalRow then runJoint ((collisions f,(domains f).length),NeighborhoodCut.normalized f)
  else none

private theorem source_sub (f : Rows) : NeighborhoodCut.normalized f ⊆ catalogue f :=
  (iterate_cut_sublist (collisions f) (domains f).length (catalogue f) (catalogue f).length).subset

private theorem source_scope (f : Rows) : InScope (leftRows f) (NeighborhoodCut.normalized f) :=
  fun j hj => catalogue_scope f j (source_sub f hj)

theorem solve_joint_sat {f : Rows} {values : List Nat} (hit : solveJoint f = some (some values)) :
    f.eval values.contains = true := by
  unfold solveJoint at hit
  split at hit
  next legal =>
    rw [← left_count] at hit
    obtain ⟨xs,full,safe,rfl⟩ := joint_sat (left_rows_unique f) (source_scope f) hit
    have original : Full (leftRows f) (catalogue f) xs :=
      ⟨fun _ h => source_sub f (full.available h),full.leftUnique,full.rightUnique,full.count⟩
    exact (output_model_iff legal original).mpr safe
  next => cases hit

theorem solve_joint_unsat {f : Rows} (hit : solveJoint f = some none) : ¬ f.Satisfiable := by
  unfold solveJoint at hit
  split at hit
  next =>
    rw [← left_count] at hit
    intro sat
    obtain ⟨xs,full,safe⟩ := source_sat_has_safe_match sat
    have reduced : Full (leftRows f) (NeighborhoodCut.normalized f) xs := by
      simpa only [NeighborhoodCut.normalized,left_count] using close_preserves (catalogue_scope f) full safe
    exact joint_unsat (left_rows_unique f) (source_scope f) hit ⟨xs,reduced,safe⟩
  next => cases hit

#print axioms joint_matching_equiv
#print axioms joint_recognition
#print axioms covers_pair_support
#print axioms solve_joint_sat
#print axioms solve_joint_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport
