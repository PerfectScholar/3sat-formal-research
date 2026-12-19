import ResidualCyclicWindowImplicationBarrier
import ResidualCyclicWindowMixedBoundary

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires
open CommonNeighbors (adjacent adjacent_iff common score links scores indexEdges cycleProbe proposed orders seeds)

set_option maxRecDepth 22500
set_option maxHeartbeats 17000000

def degreeFour (f : Formula) : Prop := ∀ u, (neighborNames f u).length ≤ 4

private theorem near_mem_distinct {f : Formula} {u v : Nat} (edge : adjacent f u v = true) :
    v ∈ f.distinctVars := by
  obtain ⟨_,r,hr,_,b,used⟩ := adjacent_iff.mp edge
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,used⟩)

theorem adjacent_score_le_three {f : Formula} (bound : degreeFour f)
    {u v : Nat} (edge : adjacent f u v = true) : score f u v ≤ 3 := by
  have missing : v ∉ common f u v := by
    intro used
    have self := (Bool.and_eq_true_iff.mp (List.mem_filter.mp used).2).2
    exact (adjacent_iff.mp self).1 rfl
  have clean : (v :: common f u v).Nodup :=
    List.nodup_cons.mpr ⟨missing,(CNF.nodup_distinctVars f).filter _⟩
  have included : v :: common f u v ⊆ neighborNames f u := by
    intro x used
    rcases List.mem_cons.mp used with rfl | seen
    · exact List.mem_filter.mpr ⟨near_mem_distinct edge,edge⟩
    · obtain ⟨present,both⟩ := List.mem_filter.mp seen
      exact List.mem_filter.mpr ⟨present,(Bool.and_eq_true_iff.mp both).1⟩
  have size := clean.length_le_of_subset included
  have small := bound u
  change (common f u v).length ≤ 3
  simp only [List.length_cons] at size
  omega

theorem low_degree_links_empty {f : Formula} (bound : degreeFour f) : links f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e used
  obtain ⟨p,hp,_⟩ := List.mem_map.mp used
  obtain ⟨listed,pass⟩ := List.mem_filter.mp hp
  change p ∈ (indexEdges f.distinctVars).map (fun key => (key,score f key.1 key.2)) at listed
  obtain ⟨key,_,rfl⟩ := List.mem_map.mp listed
  have ⟨near,four⟩ := Bool.and_eq_true_iff.mp pass
  exact (Nat.not_le_of_lt (by decide : 3 < 4)) ((beq_iff_eq.mp four) ▸ adjacent_score_le_three bound near)

theorem low_degree_cycle_none {f : Formula} (bound : degreeFour f) : cycleProbe f = none := by
  simp [cycleProbe,proposed,orders,seeds,low_degree_links_empty bound]

theorem degreeFour_subset {f g : Formula} (bound : degreeFour f) (sub : g ⊆ f) : degreeFour g := by
  intro u
  have clean : (neighborNames g u).Nodup := (CNF.nodup_distinctVars g).filter _
  have neighbors : neighborNames g u ⊆ neighborNames f u := by
    intro v listed
    have edge := (List.mem_filter.mp listed).2
    obtain ⟨different,r,used,left,right⟩ := adjacent_iff.mp edge
    have bigger : adjacent f u v = true := adjacent_iff.mpr ⟨different,r,sub used,left,right⟩
    exact List.mem_filter.mpr ⟨near_mem_distinct bigger,bigger⟩
  exact (clean.length_le_of_subset neighbors).trans (bound u)

theorem low_degree_deletions_decline {f : Formula} (bound : degreeFour f) :
    extraProbe f = none ∧ groupProbe f = none := by
  constructor
  · cases result : extraProbe f with
    | none => rfl
    | some b =>
      obtain ⟨i,_,c,pass⟩ := (extraProbe_scope f).mp ⟨b,result⟩
      have sub : (splitAt f i).2 ⊆ f := by
        intro r hr
        rcases List.mem_append.mp hr with here | there
        · exact List.mem_of_mem_take here
        · exact List.mem_of_mem_drop there
      rw [low_degree_cycle_none (degreeFour_subset bound sub)] at pass
      cases pass
  · cases result : groupProbe f with
    | none => rfl
    | some b =>
      obtain ⟨key,_,c,pass⟩ := (groupProbe_scope f).mp ⟨b,result⟩
      have sub : (groupSplit f key).2.2 ⊆ f := fun _ used => (List.mem_filter.mp used).1
      rw [low_degree_cycle_none (degreeFour_subset bound sub)] at pass
      cases pass

theorem low_degree_no_forced_names {f : Formula} (bound : degreeFour f) : mandatoryScope f = [] := by
  unfold mandatoryScope
  rw [high_names]
  apply List.filter_eq_nil_iff.mpr
  intro u _
  exact fun test => (Nat.not_le_of_lt (of_decide_eq_true test)) ((bound u).trans (by decide))

private theorem supported_empty_iff (r : Clause Nat) :
    supportedBy [] r = true ↔ r = [] := by
  cases r <;> simp [supportedBy]

private theorem mixed_empty_iff (r : Clause Nat) :
    mixedRow [] r = true ↔ r = [] := by
  have noNames : sharedNames [] r = [] := by
    unfold sharedNames
    apply List.filter_eq_nil_iff.mpr
    intro v _
    simp
  simp [mixedRow,noNames,supported_empty_iff]

private theorem filter_empty_splits {f : Formula} {select : Clause Nat → Bool}
    (none : ([] : Clause Nat) ∉ f) (exactly : ∀ r, select r = true ↔ r = []) :
    f.filter select = [] ∧ f.filter (fun r => !select r) = f := by
  have never (r : Clause Nat) (used : r ∈ f) : select r = false :=
    Bool.eq_false_of_not_eq_true (fun hit => none ((exactly r).mp hit ▸ used))
  exact ⟨List.filter_eq_nil_iff.mpr (fun r used => by simp [never r used]),
    List.filter_eq_self.mpr (fun r used => by simp [never r used])⟩

private theorem one_empty_word (f : Formula) : boundedWords f [] = [[]] := by
  change Cslib.BitString.enumList 0 = [[]]
  decide

theorem low_degree_boundaries_decline {f : Formula} (bound : degreeFour f)
    (nonempty : ([] : Clause Nat) ∉ f) :
    logBoundaryProbe f = none ∧ mixedProbe f = none := by
  have zero := low_degree_no_forced_names bound
  have oldSplit : forcedSplit f = ([],[],f) := by
    have ⟨left,right⟩ := filter_empty_splits nonempty supported_empty_iff
    simp only [forcedSplit,zero,boundarySplit,left,right]
  have newSplit : mixedJob f = ([],[],f) := by
    have ⟨left,right⟩ := filter_empty_splits nonempty mixed_empty_iff
    simp only [mixedJob,zero,mixedSplit,left,right]
  have seats : admissible f (forcedSplit f) = [[]] := by
    rw [oldSplit]
    simp [admissible,one_empty_word]
  have plans : mixedPlans f (mixedJob f) = [[]] := by
    rw [newSplit]
    unfold mixedPlans
    rw [one_empty_word]
    rfl
  constructor
  · cases result : logBoundaryProbe f with
    | none => rfl
    | some b =>
      rcases ((logBoundaryProbe_scope f).mp ⟨b,result⟩).2 with empty | ⟨answer,found⟩
      · rw [seats] at empty
        cases empty
      · rw [oldSplit] at found
        change cycleProbe f = some answer at found
        rw [low_degree_cycle_none bound] at found
        cases found
  · cases result : mixedProbe f with
    | none => rfl
    | some b =>
      rcases ((mixedProbe_scope f).mp ⟨b,result⟩).2.2 with empty | ⟨answer,found⟩
      · rw [plans] at empty
        cases empty
      · rw [newSplit] at found
        change cycleProbe f = some answer at found
        rw [low_degree_cycle_none bound] at found
        cases found

theorem copies_no_empty {f : Formula} (none : ([] : Clause Nat) ∉ f) :
    ([] : Clause Nat) ∉ wiredFormula (presentCopies f) := by
  intro used
  rcases List.mem_append.mp used with core | wire
  · obtain ⟨r,hr,eq⟩ := List.mem_map.mp core
    have rZero : r.length = 0 := by simpa [Clause.relabel] using congrArg List.length eq
    have counts : r.length ∈ f.map List.length := by
      rw [← CNF.map_length_occurrenceClauses]
      exact List.mem_map_of_mem hr
    obtain ⟨s,hs,same⟩ := List.mem_map.mp counts
    have sEmpty : s = [] := List.length_eq_zero_iff.mp (same.trans rZero)
    exact none (sEmpty ▸ hs)
  · have impossible := wire_clause_size _ _ wire
    cases impossible

theorem copy_parts_separately_sat {f : Formula} (none : ([] : Clause Nat) ∉ f) :
    (copyCore f).Satisfiable ∧ (cycleWires (copyCycleLists f)).Satisfiable := by
  constructor
  · let g := copyCore f
    let a (v : Nat) := g.flatten.contains (v,true)
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    cases r with
    | nil => exact (copies_no_empty none (List.mem_append_left _ used)).elim
    | cons l tail =>
      obtain ⟨v,b⟩ := l
      have selected : (v,b) ∈ g.flatten := List.mem_flatten.mpr ⟨_,used,List.mem_cons_self⟩
      refine (Clause.eval_eq_true_iff ..).mpr ⟨(v,b),List.mem_cons_self,?_⟩
      cases b with
      | true => exact List.contains_iff_mem.mpr selected
      | false =>
        apply Bool.eq_false_of_not_eq_true
        intro seen
        have equiv := List.inj_on_of_nodup_map (copy_core_unique f) selected (List.contains_iff_mem.mp seen) rfl
        cases equiv
  · refine ⟨fun _ => true,?_⟩
    apply (CNF.eval_flatMap_eq_true_iff ..).mpr
    intro xs _
    exact (CNF.eval_implicationCycle _ xs).mpr (fun _ _ _ _ => rfl)

private def rejection : Formula := [[(0,false)],[(0,true)]]

private theorem rejection_unsat : ¬ rejection.Satisfiable := by
  rintro ⟨a,model⟩
  have first : [(0,false)] ∈ rejection := by decide
  have second : [(0,true)] ∈ rejection := by decide
  have low : a 0 = false := CNF.eval_eq_of_mem_singleton first model
  have high : a 0 = true := CNF.eval_eq_of_mem_singleton second model
  exact Bool.false_ne_true (low.symm.trans high)

def keptSource (f : Formula) : Formula :=
  if FiveBoundary.widthCheck f && !Probe.emptyRow f then f else rejection

theorem keptSource_wide (f : Formula) : ∀ r ∈ keptSource f,r.length ≤ 3 := by
  unfold keptSource
  split
  · rename_i ok
    exact (FiveBoundary.widthCheck_exact f).mp (Bool.and_eq_true_iff.mp ok).1
  · intro r used
    simp only [rejection,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> decide

theorem keptSource_nonempty_rows (f : Formula) : ([] : Clause Nat) ∉ keptSource f := by
  unfold keptSource
  split
  · rename_i ok
    intro used
    have no := (Bool.and_eq_true_iff.mp ok).2
    rw [(Probe.emptyRow_iff f).mpr used] at no
    cases no
  · decide

theorem keptSource_exact (f : Formula) : (keptSource f).Satisfiable ↔ f ∈ ThreeSAT := by
  change (keptSource f).Satisfiable ↔ (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
  unfold keptSource
  split
  · rename_i yes
    exact (and_iff_right ((FiveBoundary.widthCheck_exact f).mp (Bool.and_eq_true_iff.mp yes).1)).symm
  · rename_i no
    refine ⟨fun h => (rejection_unsat h).elim,?_⟩
    rintro ⟨wide,a,model⟩
    have noEmpty : Probe.emptyRow f = false := by
      apply Bool.eq_false_of_not_eq_true
      intro bad
      have impossible := (CNF.eval_eq_true_iff ..).mp model [] ((Probe.emptyRow_iff f).mp bad)
      cases impossible
    exact (no (Bool.and_eq_true_iff.mpr ⟨(FiveBoundary.widthCheck_exact _).mpr wide,by simp [noEmpty]⟩)).elim

def presentForReduction (f : Formula) : CopyQuery := presentCopies (keptSource f)

theorem copy_hard_image_declined (f : Formula) :
    let g := wiredFormula (presentForReduction f)
    cycleProbe g = none ∧ extraProbe g = none ∧ degreeProbe g = none ∧
      logBoundaryProbe g = none ∧ mixedProbe g = none := by
  let g := wiredFormula (presentForReduction f)
  have low : degreeFour g := copied_degree_bound (keptSource_wide f)
  have none : ([] : Clause Nat) ∉ g := copies_no_empty (keptSource_nonempty_rows f)
  have ⟨extra,group⟩ := low_degree_deletions_decline low
  have ⟨log,mixed⟩ := low_degree_boundaries_decline low none
  exact ⟨low_degree_cycle_none low,extra,(degreeProbe_agrees g).trans group,log,mixed⟩

theorem rejection_has_satisfiable_parts :
    (presentForReduction rejection).1.Satisfiable ∧
      (cycleWires (presentForReduction rejection).2.2).Satisfiable ∧
      ¬ (wiredFormula (presentForReduction rejection)).Satisfiable := by
  have parts := copy_parts_separately_sat (keptSource_nonempty_rows rejection)
  refine ⟨parts.1,parts.2,?_⟩
  intro model
  have source := (keptSource_exact rejection).mp ((copies_exact _).mp model)
  exact rejection_unsat source.2

#print axioms adjacent_score_le_three
#print axioms low_degree_cycle_none
#print axioms degreeFour_subset
#print axioms low_degree_deletions_decline
#print axioms low_degree_boundaries_decline
#print axioms copy_parts_separately_sat
#print axioms keptSource_exact
#print axioms copy_hard_image_declined
#print axioms rejection_has_satisfiable_parts

end CanonicalResidual.SettledCutBarriers.CyclicWindow
