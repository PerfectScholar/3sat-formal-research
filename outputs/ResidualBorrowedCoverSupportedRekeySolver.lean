import ResidualBorrowedCoverSupportedRekey

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup representative)

set_option maxRecDepth 19500
set_option maxHeartbeats 1350000

def rename (color : Nat → Nat) (a : Indexed) : Job := rekey (a.1,color a.2)

def recolored (labels : Edges) (entries : List Indexed) : List Job :=
  entries.map (rename (lookup labels))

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

theorem forward {left : List Clause'} {table : Rows} {live : List Job} {xs : List Indexed}
    {color : Nat → Nat} (unique : left.Nodup) (scope : InScope left live)
    (fit : Assignment (cached ((table,left.length),live)) color)
    (sub : xs ⊆ live.zipIdx) (full : Full left live (xs.map Prod.fst)) (safe : Safe table (xs.map Prod.fst)) :
    Full left (live.zipIdx.map (rename color)) (xs.map (rename color)) := by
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
  have tags := supported_pair_kind (table := table) unique scope full hereA hereB cross
  have chose := (recorded_relation fit (sub ha) (sub hb) distinct tags).mp (key_inj equal)
  rcases (blocked_iff.mp chose).2 with oldRight | deny
  · exact cross (congrArg leftKey (List.inj_on_of_nodup_map full.rightUnique hereA hereB oldRight))
  · exact Bool.false_ne_true ((safe _ hereA _ hereB cross).symm.trans deny)

theorem backward {left : List Clause'} {table : Rows} {live : List Job} {xs : List Indexed}
    {color : Nat → Nat} (unique : left.Nodup) (scope : InScope left live)
    (fit : Assignment (cached ((table,left.length),live)) color)
    (sub : xs ⊆ live.zipIdx)
    (full : Full left (live.zipIdx.map (rename color)) (xs.map (rename color))) :
    Full left live (xs.map Prod.fst) ∧ Safe table (xs.map Prod.fst) := by
  have leftN : ((xs.map Prod.fst).map leftKey).Nodup := by
    rw [← left_unchanged color]
    exact full.leftUnique
  have rows : (xs.map (fun a => leftKey a.1)).Nodup := by
    simpa only [List.map_map,Function.comp_def] using leftN
  have resources : (xs.map (fun a => rightKey (rename color a))).Nodup := by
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
      have same := (recorded_relation fit (sub ha) (sub hb) distinct forcing).mpr rfl
      exact distinct (List.inj_on_of_nodup_map resources ha hb (congrArg rowKey same))
  refine ⟨before,?_⟩
  intro x hx y hy cross
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  apply Bool.eq_false_of_not_eq_true
  intro deny
  have distinct : a ≠ b := fun eq => cross (congrArg (fun j : Indexed => leftKey j.1) eq)
  have tags := supported_pair_kind (table := table) unique scope before hx hy cross
  have shared := (recorded_relation fit (sub ha) (sub hb) distinct tags).mpr
    (blocked_iff.mpr ⟨cross,Or.inr deny⟩)
  exact distinct (List.inj_on_of_nodup_map resources ha hb (congrArg rowKey shared))

theorem matching_equiv {left : List Clause'} {table : Rows} {live : List Job} {color : Nat → Nat}
    (unique : left.Nodup) (scope : InScope left live)
    (fit : Assignment (cached ((table,left.length),live)) color) :
    (∃ ys, Full left (live.zipIdx.map (rename color)) ys) ↔
      ∃ xs, Full left live xs ∧ Safe table xs := by
  constructor
  · rintro ⟨ys,full⟩
    obtain ⟨xs,sub,rfl⟩ := lift_selection _ full.available
    exact ⟨_,backward unique scope fit sub full⟩
  · rintro ⟨ys,full,safe⟩
    have image : live.zipIdx.map Prod.fst = live := List.zipIdx_map_fst ..
    obtain ⟨xs,sub,rfl⟩ := lift_selection Prod.fst (image.symm ▸ full.available)
    exact ⟨_,forward unique scope fit sub full safe⟩

def decideBoard (count : Nat) (live : List Job) (records : List Record) (labels : Edges) : Verdict :=
  if checked labels records then
    let picked := maximum (recolored labels live.zipIdx)
    if picked.length == count then some (some (picked.map Prod.fst)) else some none
  else none

def run (q : Request) : Verdict :=
  let records := cached q
  decideBoard q.1.2 q.2 records (aliases (joined records))

theorem run_exact_gate (q : Request) :
    (run q).isSome = true ↔ ∃ color, Assignment (cached q) color := by
  rw [← checked_exact]
  unfold run decideBoard
  dsimp only []
  split
  next gate => split <;> simp [gate]
  next gate => simp [gate]

theorem preserves_recognition {table : Rows} {count : Nat} {live : List Job}
    (prior : (runBoard table count live).isSome = true) :
    (run ((table,count),live)).isSome = true := by
  obtain ⟨color,fit⟩ := run_recognition.mp prior
  exact (run_exact_gate _).mpr ⟨color,prior_scheme_lifts count fit⟩

private theorem selected_colors {records : List Record}
    (pass : checked (aliases (joined records)) records = true) :
    Assignment records (lookup (aliases (joined records))) := by
  rintro ⟨⟨u,v⟩,flag⟩ hr
  cases flag
  · have dis := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp pass _ hr)).resolve_left Bool.false_ne_true
    exact ⟨fun eq => (bne_iff_ne.mp dis eq).elim,fun eq => (Bool.false_ne_true eq).elim⟩
  · exact ⟨fun _ => rfl,fun _ => record_true_forces hr⟩

theorem run_sat {left : List Clause'} {table : Rows} {live : List Job} {values : List Nat}
    (unique : left.Nodup) (scope : InScope left live)
    (hit : run ((table,left.length),live) = some (some values)) :
    ∃ xs, Full left live xs ∧ Safe table xs ∧ xs.map Prod.fst = values := by
  let records := cached ((table,left.length),live)
  let labels := aliases (joined records)
  let board := recolored labels live.zipIdx
  change decideBoard left.length live records labels = _ at hit
  unfold decideBoard at hit
  split at hit
  next pass =>
    dsimp only [] at hit
    split at hit
    next count =>
      have f : Full left board (maximum board) := ⟨maximum_available,maximum_left _,maximum_right _,
        beq_iff_eq.mp count⟩
      have fit : Assignment records (lookup labels) := selected_colors pass
      obtain ⟨xs,sub,image⟩ := lift_selection (rename (lookup labels)) f.available
      have back := backward unique scope fit sub (image.symm ▸ f)
      refine ⟨_,back.1,back.2,?_⟩
      rw [← Option.some.inj (Option.some.inj hit),← image]
      simp [rename,rekey,List.map_map,Function.comp_def]
    next => cases hit
  next => cases hit

theorem run_unsat {left : List Clause'} {table : Rows} {live : List Job}
    (unique : left.Nodup) (scope : InScope left live)
    (hit : run ((table,left.length),live) = some none) :
    ¬ ∃ xs, Full left live xs ∧ Safe table xs := by
  let records := cached ((table,left.length),live)
  let labels := aliases (joined records)
  change decideBoard left.length live records labels = _ at hit
  unfold decideBoard at hit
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
        ((matching_equiv unique scope (selected_colors pass)).mpr sat))
  next => cases hit

def solve (f : Rows) : Verdict :=
  if f.all legalRow then run ((collisions f,(domains f).length),NeighborhoodCut.normalized f)
  else none

private theorem source_sub (f : Rows) : NeighborhoodCut.normalized f ⊆ catalogue f :=
  (iterate_cut_sublist (collisions f) (domains f).length (catalogue f) (catalogue f).length).subset

private theorem source_scope (f : Rows) : InScope (leftRows f) (NeighborhoodCut.normalized f) :=
  fun j hj => catalogue_scope f j (source_sub f hj)

theorem solve_sat {f : Rows} {values : List Nat} (hit : solve f = some (some values)) :
    f.eval values.contains = true := by
  unfold solve at hit
  split at hit
  next legal =>
    rw [← left_count] at hit
    obtain ⟨xs,full,safe,rfl⟩ := run_sat (left_rows_unique f) (source_scope f) hit
    have original : Full (leftRows f) (catalogue f) xs :=
      ⟨fun _ h => source_sub f (full.available h),full.leftUnique,full.rightUnique,full.count⟩
    exact (output_model_iff legal original).mpr safe
  next => cases hit

theorem solve_unsat {f : Rows} (hit : solve f = some none) : ¬ f.Satisfiable := by
  unfold solve at hit
  split at hit
  next =>
    rw [← left_count] at hit
    intro sat
    obtain ⟨xs,full,safe⟩ := source_sat_has_safe_match sat
    have reduced : Full (leftRows f) (NeighborhoodCut.normalized f) xs := by
      simpa only [NeighborhoodCut.normalized,left_count] using close_preserves (catalogue_scope f) full safe
    exact run_unsat (left_rows_unique f) (source_scope f) hit ⟨xs,reduced,safe⟩
  next => cases hit

#print axioms matching_equiv
#print axioms run_exact_gate
#print axioms preserves_recognition
#print axioms solve_sat
#print axioms solve_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport
