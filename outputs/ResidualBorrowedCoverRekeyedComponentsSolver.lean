import ResidualBorrowedCoverRekeyedComponents

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 1400000

def rekey (a : Marked) : Job := (a.1.1,leftKey a.1,rowKey a.2)

private theorem row_key_inj : Function.Injective rowKey := by
  intro a b eq
  simpa [rowKey] using eq

private theorem pick_origins {A B : Type} (f : A → B) {pool : List A} {selected : List B}
    (sub : selected ⊆ pool.map f) : ∃ xs ⊆ pool, xs.map f = selected := by
  induction selected with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons head tail ih =>
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (sub (List.mem_cons_self ..))
    obtain ⟨xs,hxs,read⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    exact ⟨a :: xs, fun _ h => (List.mem_cons.mp h).elim (fun same => same.symm ▸ ha) (fun h => hxs h),
      by rw [List.map_cons,eq,read]⟩

private theorem rekey_rows (xs : List Marked) :
    (xs.map rekey).map leftKey = (xs.map Prod.fst).map leftKey := by
  simp only [List.map_map,Function.comp_def,rekey,leftKey]

theorem rekey_from_safe {left : List Clause'} {table : Rows} {entries xs : List Marked}
    (checked : Checked table entries) (sub : xs ⊆ entries)
    (full : Full left (entries.map Prod.fst) (xs.map Prod.fst)) (safe : Safe table (xs.map Prod.fst)) :
    Full left (entries.map rekey) (xs.map rekey) := by
  refine ⟨List.map_subset rekey sub, by rw [rekey_rows]; exact full.leftUnique, ?_, by simpa using full.count⟩
  have rows : (xs.map (fun a => leftKey a.1)).Nodup := by
    simpa only [List.map_map,Function.comp_def] using full.leftUnique
  rw [List.map_map]
  apply (List.nodup_map_iff_inj_on (List.Nodup.of_map _ rows)).mpr
  intro a ha b hb same
  by_contra different
  have apart : leftKey a.1 ≠ leftKey b.1 :=
    fun eq => different (List.inj_on_of_nodup_map rows ha hb eq)
  have clash := (checked a (sub ha) b (sub hb) apart).mp (row_key_inj same)
  rcases (blocked_iff.mp clash).2 with resource | taboo
  · have jobsEq := List.inj_on_of_nodup_map full.rightUnique (List.mem_map_of_mem ha) (List.mem_map_of_mem hb) resource
    exact apart (congrArg leftKey jobsEq)
  · exact Bool.false_ne_true ((safe _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)
      apart).symm.trans taboo)

theorem rekey_to_safe {left : List Clause'} {table : Rows} {entries xs : List Marked}
    (checked : Checked table entries) (sub : xs ⊆ entries)
    (full : Full left (entries.map rekey) (xs.map rekey)) :
    Full left (entries.map Prod.fst) (xs.map Prod.fst) ∧ Safe table (xs.map Prod.fst) := by
  have leftUnique : ((xs.map Prod.fst).map leftKey).Nodup := by
    rw [← rekey_rows]
    exact full.leftUnique
  have rows : (xs.map (fun a => leftKey a.1)).Nodup := by
    simpa only [List.map_map,Function.comp_def] using leftUnique
  have newRight : (xs.map (fun a => rightKey (rekey a))).Nodup := by
    simpa only [List.map_map,Function.comp_def] using full.rightUnique
  refine ⟨⟨List.map_subset Prod.fst sub,leftUnique,?_,by simpa using full.count⟩,?_⟩
  · rw [List.map_map]
    apply (List.nodup_map_iff_inj_on (List.Nodup.of_map _ rows)).mpr
    intro a ha b hb same
    by_contra different
    have apart : leftKey a.1 ≠ leftKey b.1 :=
      fun eq => different (List.inj_on_of_nodup_map rows ha hb eq)
    have common := (checked a (sub ha) b (sub hb) apart).mpr (blocked_iff.mpr ⟨apart,Or.inl same⟩)
    exact different (List.inj_on_of_nodup_map newRight ha hb (congrArg rowKey common))
  · intro a ha b hb apart
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    apply Bool.eq_false_of_not_eq_true
    intro clash
    have common := (checked x (sub hx) y (sub hy) apart).mpr (blocked_iff.mpr ⟨apart,Or.inr clash⟩)
    have same := List.inj_on_of_nodup_map newRight hx hy (congrArg rowKey common)
    exact apart (congrArg (fun z : Marked => leftKey z.1) same)

theorem quotient_exact {left : List Clause'} {table : Rows} {entries : List Marked}
    (checked : Checked table entries) :
    (∃ ys, Full left (entries.map rekey) ys) ↔
      ∃ xs, Full left (entries.map Prod.fst) xs ∧ Safe table xs := by
  constructor
  · rintro ⟨ys,full⟩
    obtain ⟨xs,sub,rfl⟩ := pick_origins rekey full.available
    exact ⟨_,rekey_to_safe checked sub full⟩
  · rintro ⟨ys,full,safe⟩
    obtain ⟨xs,sub,rfl⟩ := pick_origins Prod.fst full.available
    exact ⟨_,rekey_from_safe checked sub full safe⟩

def execute (table : Rows) (count : Nat) (entries : List Marked) : Verdict :=
  if check table entries then
    let picked := maximum (entries.map rekey)
    if picked.length == count then some (some (picked.map Prod.fst)) else some none
  else none

def annotate (table : Rows) (live : List Job) : List Marked :=
  prepare table live.zipIdx

theorem annotate_original (table : Rows) (live : List Job) :
    (annotate table live).map Prod.fst = live := by
  simp only [annotate,prepare,label_preserves_jobs,List.zipIdx_map_fst]

def runBoard (table : Rows) (count : Nat) (live : List Job) : Verdict :=
  execute table count (annotate table live)

theorem run_recognition {table : Rows} {count : Nat} {live : List Job} :
    (runBoard table count live).isSome = true ↔
      ∃ color, Represents table live.zipIdx color := by
  rw [← discovers_exactly]
  unfold runBoard execute annotate
  split <;> rename_i gate
  · dsimp only []
    split <;> simp [gate]
  · simp [gate]

theorem run_sat {left : List Clause'} {table : Rows} {live : List Job} {values : List Nat}
    (hit : runBoard table left.length live = some (some values)) :
    ∃ xs, Full left live xs ∧ Safe table xs ∧ xs.map Prod.fst = values := by
  let entries := annotate table live
  let board := entries.map rekey
  change execute table left.length entries = _ at hit
  unfold execute at hit
  split at hit
  next gate =>
    dsimp only [] at hit
    split at hit
    next count =>
      have valuesEq := Option.some.inj (Option.some.inj hit)
      have full : Full left board (maximum board) := ⟨maximum_available,maximum_left _,maximum_right _,
        beq_iff_eq.mp count⟩
      obtain ⟨xs,sub,found⟩ := pick_origins rekey full.available
      have back := rekey_to_safe (check_exact.mp gate) sub (found.symm ▸ full)
      rw [annotate_original] at back
      refine ⟨xs.map Prod.fst,back.1,back.2,?_⟩
      rw [← valuesEq,← found]
      simp [List.map_map,Function.comp_def,rekey]
    next => cases hit
  next => cases hit

theorem run_unsat {left : List Clause'} {table : Rows} {live : List Job}
    (scope : InScope left live) (hit : runBoard table left.length live = some none) :
    ¬ ∃ xs, Full left live xs ∧ Safe table xs := by
  let entries := annotate table live
  change execute table left.length entries = _ at hit
  unfold execute at hit
  split at hit
  next gate =>
    dsimp only [] at hit
    split at hit
    next => cases hit
    next refused =>
      rintro ⟨xs,full,safe⟩
      have originals : entries.map Prod.fst = live := annotate_original table live
      have scope' : InScope left (entries.map rekey) := by
        intro j hj
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
        exact scope a.1 (originals ▸ List.mem_map_of_mem ha)
      have yes := (reaches_exact scope').mpr ((quotient_exact (check_exact.mp gate)).mpr
        ⟨xs,originals.symm ▸ full,safe⟩)
      exact refused yes
  next => cases hit

def solveRekey (f : Rows) : Verdict :=
  if f.all legalRow then runBoard (collisions f) (domains f).length (NeighborhoodCut.normalized f)
  else none

private theorem source_sub (f : Rows) : NeighborhoodCut.normalized f ⊆ catalogue f :=
  (iterate_cut_sublist (collisions f) (domains f).length (catalogue f) (catalogue f).length).subset

theorem formula_sat {f : Rows} {values : List Nat} (verdict : solveRekey f = some (some values)) :
    f.eval values.contains = true := by
  unfold solveRekey at verdict
  split at verdict
  next legal =>
    rw [← left_count] at verdict
    obtain ⟨xs,full,safe,rfl⟩ := run_sat verdict
    have original : Full (leftRows f) (catalogue f) xs :=
      ⟨fun _ h => source_sub f (full.available h),full.leftUnique,full.rightUnique,full.count⟩
    exact (output_model_iff legal original).mpr safe
  next => cases verdict

theorem formula_unsat {f : Rows} (verdict : solveRekey f = some none) : ¬ f.Satisfiable := by
  unfold solveRekey at verdict
  split at verdict
  next =>
    rw [← left_count] at verdict
    have scope : InScope (leftRows f) (NeighborhoodCut.normalized f) :=
      fun j hj => catalogue_scope f j (source_sub f hj)
    intro sat
    obtain ⟨xs,full,safe⟩ := source_sat_has_safe_match sat
    have reduced : Full (leftRows f) (NeighborhoodCut.normalized f) xs := by
      simpa only [NeighborhoodCut.normalized,left_count] using close_preserves (catalogue_scope f) full safe
    exact run_unsat scope verdict ⟨xs,reduced,safe⟩
  next => cases verdict

#print axioms quotient_exact
#print axioms run_recognition
#print axioms run_sat
#print axioms run_unsat
#print axioms formula_sat
#print axioms formula_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey
