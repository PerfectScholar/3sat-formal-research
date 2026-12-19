import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionPlanRun
import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionDominance

/-! Store a dominance antichain rather than all reachable records. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

section

variable {I J : Type} [DecidableEq I] [DecidableEq J]

structure DominanceCover (kept full : RecordTable I J) : Prop where
  subset : kept ⊆ full
  covers : ∀ worse ∈ full, ∃ better ∈ kept, RecordDominates better worse

theorem DominanceCover.refl (table : RecordTable I J) : DominanceCover table table :=
  ⟨fun _ h => h,fun r h => ⟨r,h,RecordDominates.refl _⟩⟩

theorem DominanceCover.trans {small middle full : RecordTable I J}
    (low : DominanceCover small middle) (high : DominanceCover middle full) : DominanceCover small full := by
  refine ⟨fun _ h => high.subset (low.subset h),?_⟩
  intro r hr
  obtain ⟨mid,hm,better⟩ := high.covers r hr
  obtain ⟨top,ht,best⟩ := low.covers mid hm
  exact ⟨top,ht,best.trans better⟩

def insertUndominated (table : RecordTable I J) (new : MixedRecord I J) : RecordTable I J :=
  if table.any (fun old => recordDominates old new) then table
  else new :: table.filter (fun old => !recordDominates new old)

theorem insertUndominated_sublist (table : RecordTable I J) (new : MixedRecord I J) :
    List.Sublist (insertUndominated table new) (new :: table) := by
  unfold insertUndominated
  split
  · exact List.sublist_cons_self _ _
  · exact List.filter_sublist.cons_cons _

theorem insertUndominated_cover (table : RecordTable I J) (new : MixedRecord I J) :
    DominanceCover (insertUndominated table new) (new :: table) := by
  refine ⟨(insertUndominated_sublist table new).subset,?_⟩
  intro old used
  unfold insertUndominated
  split
  · rename_i someBetter
    rcases List.mem_cons.mp used with rfl | seen
    · obtain ⟨better,kept,above⟩ := List.any_eq_true.mp someBetter
      exact ⟨better,kept,(recordDominates_exact ..).mp above⟩
    · exact ⟨old,seen,RecordDominates.refl _⟩
  · rcases List.mem_cons.mp used with rfl | seen
    · exact ⟨_,List.mem_cons_self,RecordDominates.refl _⟩
    · cases above : recordDominates new old
      · exact ⟨old,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨seen,by simp [above]⟩),
          RecordDominates.refl _⟩
      · exact ⟨new,List.mem_cons_self,(recordDominates_exact ..).mp above⟩

def DominanceAntichain (table : RecordTable I J) : Prop :=
  table.Pairwise fun a b => ¬ RecordDominates a b ∧ ¬ RecordDominates b a

theorem insertUndominated_antichain {table : RecordTable I J} (old : DominanceAntichain table)
    (new : MixedRecord I J) : DominanceAntichain (insertUndominated table new) := by
  unfold insertUndominated
  split
  · exact old
  · rename_i fresh
    apply List.pairwise_cons.mpr
    refine ⟨?_,old.filter _⟩
    intro r has
    obtain ⟨seen,retained⟩ := List.mem_filter.mp has
    refine ⟨fun lower => ?_,fun higher => ?_⟩
    · have h := (recordDominates_exact ..).mpr lower
      rw [h] at retained
      cases retained
    · exact fresh (List.any_eq_true.mpr ⟨r,seen,(recordDominates_exact ..).mpr higher⟩)

def pruneRecords (table : RecordTable I J) : RecordTable I J :=
  table.foldr (fun r acc => insertUndominated acc r) []

theorem pruneRecords_sublist (table : RecordTable I J) : List.Sublist (pruneRecords table) table := by
  induction table with
  | nil => exact List.Sublist.slnil
  | cons r rs ih => exact (insertUndominated_sublist (pruneRecords rs) r).trans (ih.cons_cons r)

theorem pruneRecords_cover (table : RecordTable I J) : DominanceCover (pruneRecords table) table := by
  induction table with
  | nil => exact DominanceCover.refl []
  | cons r rs ih =>
    apply (insertUndominated_cover (pruneRecords rs) r).trans
    refine ⟨fun _ h => List.mem_cons.mpr ((List.mem_cons.mp h).imp id (fun seen => ih.subset seen)),?_⟩
    intro s used
    rcases List.mem_cons.mp used with rfl | seen
    · exact ⟨_,List.mem_cons_self,RecordDominates.refl _⟩
    · obtain ⟨better,hb,above⟩ := ih.covers s seen
      exact ⟨better,List.mem_cons_of_mem _ hb,above⟩

theorem pruneRecords_antichain (table : RecordTable I J) : DominanceAntichain (pruneRecords table) := by
  induction table with
  | nil => exact List.Pairwise.nil
  | cons r rs ih => exact insertUndominated_antichain ih r

theorem mem_extendPlanTable {table : RecordTable I J} {plan : CutPlan I J} {out : MixedRecord I J} :
    out ∈ extendPlanTable table plan ↔ ∃ old ∈ table, ∃ bit, applyPlan plan old bit = some out := by
  unfold extendPlanTable planBranches
  simp only [List.mem_dedup,List.mem_flatMap,List.mem_append,Option.mem_toList]
  constructor
  · rintro ⟨old,used,left | right⟩
    · exact ⟨old,used,false,left⟩
    · exact ⟨old,used,true,right⟩
  · rintro ⟨old,used,bit,step⟩
    exact ⟨old,used,by cases bit <;> simp [step]⟩

theorem extendPlanTable_cover {kept full : RecordTable I J} (cover : DominanceCover kept full)
    (plan : CutPlan I J) : DominanceCover (extendPlanTable kept plan) (extendPlanTable full plan) := by
  constructor
  · intro r h
    obtain ⟨before,hb,bit,step⟩ := mem_extendPlanTable.mp h
    exact mem_extendPlanTable.mpr ⟨before,cover.subset hb,bit,step⟩
  · intro r h
    obtain ⟨before,hb,bit,step⟩ := mem_extendPlanTable.mp h
    obtain ⟨better,keeps,dominates⟩ := cover.covers before hb
    obtain ⟨next,advanced,above⟩ := applyPlan_simulates plan bit dominates step
    exact ⟨next,mem_extendPlanTable.mpr ⟨better,keeps,bit,advanced⟩,above⟩

def extendPrunedTable (table : RecordTable I J) (plan : CutPlan I J) : RecordTable I J :=
  pruneRecords (extendPlanTable table plan)

def runPrunedPlans (plans : List (CutPlan I J)) (seed : RecordTable I J) : RecordTable I J :=
  plans.foldl extendPrunedTable (pruneRecords seed)

theorem runPrunedPlans_cover (plans : List (CutPlan I J)) (seed : RecordTable I J) :
    DominanceCover (runPrunedPlans plans seed) (runPlans plans seed) := by
  have run (kept full : RecordTable I J) (cover : DominanceCover kept full) :
      DominanceCover (plans.foldl extendPrunedTable kept) (plans.foldl extendPlanTable full) := by
    induction plans generalizing kept full with
    | nil => exact cover
    | cons p rest ih =>
      exact ih _ _ ((pruneRecords_cover _).trans (extendPlanTable_cover cover p))
  exact run _ _ (pruneRecords_cover seed)

theorem runPrunedPlans_isEmpty (plans : List (CutPlan I J)) (seed : RecordTable I J) :
    (runPrunedPlans plans seed).isEmpty = (runPlans plans seed).isEmpty := by
  have cover := runPrunedPlans_cover plans seed
  apply Bool.eq_iff_iff.mpr
  simp only [List.isEmpty_iff]
  constructor
  · intro none
    by_contra has
    obtain ⟨s,seen⟩ := List.exists_mem_of_ne_nil _ has
    obtain ⟨better,kept,_⟩ := cover.covers s seen
    rw [none] at kept
    exact List.not_mem_nil kept
  · intro none
    by_contra has
    obtain ⟨s,seen⟩ := List.exists_mem_of_ne_nil _ has
    have kept := cover.subset seen
    rw [none] at kept
    exact List.not_mem_nil kept

theorem runPrunedPlans_antichain (plans : List (CutPlan I J)) (seed : RecordTable I J) :
    DominanceAntichain (runPrunedPlans plans seed) := by
  have preserve (table : RecordTable I J) (good : DominanceAntichain table) :
      DominanceAntichain (plans.foldl extendPrunedTable table) := by
    induction plans generalizing table with
    | nil => exact good
    | cons p rest ih => exact ih _ (pruneRecords_antichain (extendPlanTable table p))
  exact preserve _ (pruneRecords_antichain seed)

theorem DominanceAntichain.length_eq_one_of_top {table : RecordTable I J} (anti : DominanceAntichain table)
    (top : MixedRecord I J) (present : top ∈ table) (maximal : ∀ s ∈ table, RecordDominates top s) :
    table.length = 1 := by
  cases table with
  | nil => exact (List.not_mem_nil present).elim
  | cons first rest =>
    have empty : rest = [] := by
      by_contra has
      obtain ⟨next,seen⟩ := List.exists_mem_of_ne_nil _ has
      obtain ⟨other,_⟩ := List.pairwise_cons.mp anti
      rcases List.mem_cons.mp present with rfl | inRest
      · exact (other next seen).1 (maximal next (List.mem_cons_of_mem _ seen))
      · exact (other top inRest).2 (maximal first List.mem_cons_self)
    simp [empty]

end

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.runPrunedPlans_isEmpty
