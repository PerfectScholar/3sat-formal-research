import ResidualBorrowedCoverSupportedMatching

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SemanticSupport CanonicalResidual.ProjectionWidth
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open CanonicalResidual.ChainMatching.Resources (option_index)
open scoped List

set_option maxRecDepth 19000
set_option maxHeartbeats 1500000

def source (f : Rows) : ChoicePair.State :=
  (domains f, ChoicePair.initialRelation (collisions f) (pool f))

def colored (f : Rows) : List ChoiceMatching.Tag := ChoicePair.MatchingRelaxation.tags (source f)

def catalogue (f : Rows) : List Job := (colored f).map job

def leftRows (f : Rows) : List Clause' := (domains f).map (fun d => rowKey d.2)

private theorem row_inj : Function.Injective rowKey := by
  intro a b h
  simpa [rowKey] using h

theorem left_count (f : Rows) : (leftRows f).length = (domains f).length := by
  simp [leftRows]

theorem left_rows_unique (f : Rows) : (leftRows f).Nodup := by
  have idx : ((domains f).map Prod.snd).Nodup := by simp [domains,List.zipIdx_map_snd,List.nodup_range']
  simpa only [leftRows,List.map_map,Function.comp_def] using idx.map row_inj

private theorem choice_present {f : Rows} {t : ChoiceMatching.Tag} (ht : t ∈ colored f) : t.1 ∈ pool f :=
  ChoicePair.MatchingRelaxation.tags_domain.mp (List.mem_map_of_mem ht)

private theorem read_job {f : Rows} {j : Job} (hj : j ∈ catalogue f) :
    ∃ i : Fin (groups f).length, leftKey j = rowKey i.val ∧ (j.1,true) ∈ (groups f)[i.val] := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
  obtain ⟨hi,literal⟩ := option_index.mp (choice_present ht)
  have group := List.getElem_mem (l := groups f) hi
  have sign := List.all_eq_true.mp (List.mem_filter.mp group).2 _ literal
  refine ⟨⟨t.1.1,hi⟩,rfl,?_⟩
  change (t.1.2.1,true) ∈ (groups f)[t.1.1]
  have same : t.1.2 = (t.1.2.1,true) := Prod.ext rfl sign
  exact same ▸ literal

theorem catalogue_scope (f : Rows) : InScope (leftRows f) (catalogue f) := by
  intro j hj
  obtain ⟨i,eq,_⟩ := read_job hj
  rw [eq]
  exact List.mem_map_of_mem (ChoiceMatching.at_zip _ i)

private theorem all_positive (f : Rows) :
    ChainMatching.Resources.positiveRows ((groups f).map (List.map Prod.fst)) = groups f := by
  unfold ChainMatching.Resources.positiveRows
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (groups f)]
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp_apply,List.map_map]
  conv => rhs; rw [← List.map_id r]
  apply List.map_congr_left
  intro l hl
  exact Prod.ext rfl (List.all_eq_true.mp (List.mem_filter.mp hr).2 l hl).symm

theorem model_for_catalogue {f : Rows} (sat : f.Satisfiable) :
    ChoicePair.Model (source f) := by
  obtain ⟨a,model⟩ := sat
  have yes := (CNF.eval_eq_true_iff ..).mp model
  have both : (ChainMatching.Resources.project f ((groups f).map (List.map Prod.fst))).eval a = true := by
    rw [ChainMatching.Resources.project,all_positive,CNF.eval_append,Bool.and_eq_true_iff]
    exact ⟨(CNF.eval_eq_true_iff ..).mpr (fun r hr => yes r (List.mem_filter.mp hr).1),
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => yes r (List.mem_filter.mp hr).1)⟩
  have correlated := (ChainMatching.Resources.project_exact f _).mp ⟨a,both⟩
  simpa only [all_positive,source,domains,pool] using correlated

private theorem distinct_codes : Function.Injective colorKey := by
  intro a b h
  rcases a with ⟨i,l⟩
  rcases b with ⟨j,r⟩
  simp [colorKey] at h
  exact Prod.ext h.1 h.2

theorem sat_has_full_relaxation {f : Rows} (sat : f.Satisfiable) :
    ∃ ps, Full (leftRows f) (catalogue f) ps := by
  have unique : ChoicePair.Unique (source f) := by simp [source,ChoicePair.Unique,domains,List.zipIdx_map_snd,List.nodup_range']
  have shapes := ChoicePair.MatchingRelaxation.tags_valid (source f)
  have cover : ChoicePair.options (source f).1 ⊆ (colored f).map Prod.fst :=
    fun _ h => ChoicePair.MatchingRelaxation.tags_cover _ h
  obtain ⟨chooseColor,distinct,hit⟩ := ChoicePair.MatchingRelaxation.model_gives_matching unique shapes cover (model_for_catalogue sat)
  let matrix := ChoiceMatching.lists (colored f) (domains f)
  let domainAt (i : Fin matrix.length) : ChoicePair.Domain :=
    (domains f)[i.val]'(by simpa [matrix,ChoiceMatching.lists] using i.isLt)
  have domain_id (i : Fin matrix.length) : (domainAt i).2 = i.val := by
    simp [domainAt,domains,List.getElem_zipIdx]
  have read (i : Fin matrix.length) : ∃ t ∈ colored f, t.1.1 = i.val ∧ t.2 = chooseColor i := by
    have here := hit i
    change chooseColor i ∈ matrix[i.val] at here
    simp only [matrix,ChoiceMatching.lists,List.getElem_map] at here
    obtain ⟨t,used,same⟩ := List.mem_map.mp here
    obtain ⟨listed,row⟩ := List.mem_filter.mp used
    exact ⟨t,listed,(beq_iff_eq.mp row).trans (domain_id i),same⟩
  choose picked memPicked rowPicked colorPicked using read
  let ps := (List.finRange matrix.length).map fun i => job (picked i)
  have la : Function.Injective (fun i => leftKey (job (picked i))) := by
    intro i j same
    exact Fin.ext ((rowPicked i).symm.trans ((row_inj same).trans (rowPicked j)))
  have ra : Function.Injective (fun i => rightKey (job (picked i))) := by
    intro i j same
    exact distinct ((colorPicked i).symm.trans ((distinct_codes same).trans (colorPicked j)))
  refine ⟨ps,⟨?_,?_,?_,?_⟩⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact List.mem_map_of_mem (memPicked i)
  · simpa only [ps,List.map_map,Function.comp_def] using (List.nodup_finRange _).map la
  · simpa only [ps,List.map_map,Function.comp_def] using (List.nodup_finRange _).map ra
  · simp [ps,matrix,ChoiceMatching.lists,leftRows]

theorem output_model_iff {f : Rows} {ps : List Job} (legal : f.all legalRow = true)
    (full : Full (leftRows f) (catalogue f) ps) :
    f.eval (ps.map Prod.fst).contains = true ↔ Safe (collisions f) ps := by
  let a := (ps.map Prod.fst).contains
  constructor
  · intro model j hj k hk _
    apply Bool.eq_false_of_not_eq_true
    intro conflicting
    have onJ : a j.1 = true := List.contains_iff_mem.mpr (List.mem_map_of_mem hj)
    have onK : a k.1 = true := List.contains_iff_mem.mpr (List.mem_map_of_mem hk)
    have every := (CNF.eval_eq_true_iff ..).mp model
    rcases Bool.or_eq_true_iff.mp conflicting with forward | reverse
    · have impossible := every _ (List.mem_filter.mp (List.contains_iff_mem.mp forward)).1
      change Clause.eval a [(j.1,false),(k.1,false)] = true at impossible
      simp [Clause.eval_cons,Literal.eval,onJ,onK] at impossible
    · have impossible := every _ (List.mem_filter.mp (List.contains_iff_mem.mp reverse)).1
      change Clause.eval a [(k.1,false),(j.1,false)] = true at impossible
      simp [Clause.eval_cons,Literal.eval,onJ,onK] at impossible
  · intro safe
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp legal r hr) with pos | neg
    · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_filter.mpr ⟨hr,pos⟩ : r ∈ groups f)
      let key := rowKey i
      have keyLive : key ∈ leftRows f := List.mem_map_of_mem (ChoiceMatching.at_zip _ ⟨i,hi⟩)
      obtain ⟨j,hj,keyRead⟩ := full_uses_row (left_rows_unique f) (catalogue_scope f) full keyLive
      obtain ⟨q,slot,lit⟩ := read_job (full.available hj)
      have same : q.val = i := row_inj (slot.symm.trans keyRead)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(j.1,true),by simpa only [same,groups] using lit,
        List.contains_iff_mem.mpr (List.mem_map_of_mem hj)⟩
    · have inTable : r ∈ collisions f := List.mem_filter.mpr ⟨hr,neg⟩
      obtain ⟨x,y,distinct,rfl⟩ := ChainMatching.Resources.table_row inTable
      apply Bool.eq_true_of_not_eq_false
      intro fails
      have onX : a x = true := (Clause.eval_eq_false_iff ..).mp fails (x,false) (by simp)
      have onY : a y = true := (Clause.eval_eq_false_iff ..).mp fails (y,false) (by simp)
      obtain ⟨j,hj,eqX⟩ := List.mem_map.mp (List.contains_iff_mem.mp onX)
      obtain ⟨k,hk,eqY⟩ := List.mem_map.mp (List.contains_iff_mem.mp onY)
      have different : leftKey j ≠ leftKey k := by
        intro same
        have matchJob := List.inj_on_of_nodup_map full.leftUnique hj hk same
        exact distinct (eqX.symm.trans ((congrArg Prod.fst matchJob).trans eqY))
      have bad : clash (collisions f) j.1 k.1 = true := by
        rw [eqX,eqY]
        exact Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr inTable))
      exact Bool.false_ne_true ((safe j hj k hk different).symm.trans bad)

theorem exact_on_all_matchings {f : Rows} (legal : f.all legalRow = true) :
    certified (collisions f) (domains f).length (catalogue f) = true ↔
      ∀ ps, Full (leftRows f) (catalogue f) ps → f.eval (ps.map Prod.fst).contains = true := by
  rw [← left_count,certified_exact (left_rows_unique f) (catalogue_scope f)]
  exact ⟨fun safe ps h => (output_model_iff legal h).mpr (safe ps h),
    fun sat ps h => (output_model_iff legal h).mp (sat ps h)⟩

abbrev Verdict := Option (Option (List Nat))

def finish (f : Rows) (n : Nat) (js : List Job) (picked : List Job) : Verdict :=
  if picked.length == n then
    if certified (collisions f) n js then some (some (picked.map Prod.fst)) else none
  else some none

def solve (f : Rows) : Verdict :=
  if f.all legalRow then
    let js := catalogue f
    finish f (domains f).length js (maximum js)
  else none

theorem solve_sat_sound {f : Rows} {vs : List Nat} (hit : solve f = some (some vs)) :
    f.eval vs.contains = true := by
  unfold solve at hit
  split at hit
  next legal =>
    simp only [finish] at hit
    split at hit
    next enough =>
      split at hit
      next verified =>
        have same := Option.some.inj (Option.some.inj hit)
        subst vs
        have found : Full (leftRows f) (catalogue f) (maximum (catalogue f)) :=
          ⟨maximum_available,maximum_left _,maximum_right _,(beq_iff_eq.mp enough).trans (left_count f).symm⟩
        exact (exact_on_all_matchings legal).mp verified _ found
      next => simp at hit
    next => simp at hit
  next => simp at hit

theorem solve_unsat_sound {f : Rows} (hit : solve f = some none) : ¬ f.Satisfiable := by
  intro sat
  have full := (reaches_exact (catalogue_scope f)).mpr (sat_has_full_relaxation sat)
  have count := (beq_iff_eq.mp full).trans (left_count f)
  unfold solve at hit
  split at hit
  next =>
    rw [finish,ite_eq_left (beq_iff_eq.mpr count)] at hit
    split at hit <;> simp at hit
  next => simp at hit

theorem solve_covers_certified {f : Rows} (legal : f.all legalRow = true)
    (safe : certified (collisions f) (domains f).length (catalogue f) = true) :
    (solve f).isSome = true := by
  simp only [solve,legal,ite_true,finish,safe]
  split <;> rfl

#print axioms sat_has_full_relaxation
#print axioms exact_on_all_matchings
#print axioms solve_sat_sound
#print axioms solve_unsat_sound
#print axioms solve_covers_certified

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching
