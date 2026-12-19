import ResidualInterfaceUnits
import ResidualSplitProjection

/-! The six exposed unit consequences finish the two anchor tiles. -/
namespace CanonicalResidual.InterfaceUnits

open Finset Cslib.Logic.PL Phase PropagationRepair GridBarrier

def negativeMarks : Row := {(1,false),(5,false),(6,false),(10,false),(14,false),(15,false)}

def fullPhase : Row := SplitSigns.phase ∪ negativeMarks

theorem full_consistent : ¬ Tautological fullPhase := by decide

theorem full_names : Obligation.names fullPhase = Finset.range 18 := by decide

theorem full_near {v : Nat} (named : v ∈ Obligation.names fullPhase) : v < 18 :=
  Finset.mem_range.mp (full_names ▸ named)

theorem full_phase_includes : SplitSigns.phase ⊆ fullPhase := Finset.subset_union_left

private def corners : Key := gridOf balancedShape 0 ∪ gridOf balancedShape 1

theorem corners_subset (f : Key) : corners ⊆ SplitSigns.split f := by
  have left : 0 ∈ vars (Separator.seed f) := mem_vars.mpr ⟨Separator.seedRow,
    Finset.mem_union_right _ (Finset.mem_singleton_self _),true,by decide⟩
  have right : 1 ∈ vars (Separator.seed f) := mem_vars.mpr ⟨Separator.seedRow,
    Finset.mem_union_right _ (Finset.mem_singleton_self _),true,by decide⟩
  intro row used
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  rcases Finset.mem_union.mp used with a | b
  · exact Finset.mem_biUnion.mpr ⟨0,left,a⟩
  · exact Finset.mem_biUnion.mpr ⟨1,right,b⟩

theorem negative_sources : ∀ l ∈ negativeMarks,
    ∃ r ∈ corners, l ∈ r ∧ ∀ w ∈ r, w ≠ l → opposite w ∈ SplitSigns.phase := by decide

private theorem hit_corners : ∀ r ∈ corners, ¬ Disjoint r fullPhase := by decide

private theorem filter_distant (row : Row) (far : ∀ l ∈ row, 18 ≤ l.1) :
    row.filter (fun l => l.1 ∉ Obligation.names fullPhase) = row :=
  Finset.filter_true_of_mem fun l hl named => (Nat.not_lt_of_ge (far l hl)) (full_near named)

theorem full_restrict_wide (f : Key) (width : ∀ row ∈ f, 1 < row.card) :
    ∀ r ∈ restrictPlan (SplitSigns.split f) fullPhase, 1 < r.card := by
  intro r known
  obtain ⟨c,hc,apart,rfl⟩ := mem_restrictPlan.mp known
  rcases SplitSigns.classify hc with source | ⟨root,tile⟩ | link | guard
  · have far : ∀ l ∈ c, 18 ≤ l.1 := by
      intro l used
      obtain ⟨v,h⟩ := Grids.source_literal source used
      omega
    rw [filter_distant c far]
    obtain ⟨r,hr,rfl⟩ := mem_rename.mp source
    obtain ⟨q,hq,rfl⟩ := mem_rename.mp hr
    simpa only [Finset.card_map] using width q hq
  · have eq : 2 ≤ root := by
      by_contra far
      have choice : root = 0 ∨ root = 1 := by omega
      rcases choice with rfl | rfl
      · exact hit_corners c (Finset.mem_union_left _ tile) apart
      · exact hit_corners c (Finset.mem_union_right _ tile) apart
    obtain ⟨three,locality⟩ := grid_row_info tile
    rw [filter_distant c (fun l hl => (by omega : 18 ≤ 9*root).trans (locality l hl).1),three]
    decide
  · obtain ⟨s,i,v,_,_,_,rfl⟩ := SplitSigns.mem_links.mp link
    have member : (SplitSigns.lo s i,true) ∈ SplitSigns.phase :=
      Finset.mem_image.mpr ⟨_,SplitSigns.endpoint_left s i,rfl⟩
    exact (Finset.disjoint_left.mp apart (by simp [busRow]) (full_phase_includes member)).elim
  · obtain ⟨a,ha,sub⟩ := Finset.mem_biUnion.mp guard
    obtain ⟨root,used,rfl⟩ := Finset.mem_image.mp sub
    have far := Obligation.sourceRoots_ge used
    have anchor : a ∈ Obligation.names fullPhase := by
      rw [full_names]
      exact Finset.mem_range.mpr (SplitSigns.end_small a ha)
    have away (i : Nat) : shift root i ∉ Obligation.names fullPhase := by
      intro h
      have small := full_near h
      change 9*root+i < 18 at small
      omega
    have post : (Obligation.guard a root).filter (fun l => l.1 ∉ Obligation.names fullPhase) = Grids.supportRow root := by
      simp [Obligation.guard,Grids.supportRow,Finset.filter_insert,Finset.filter_singleton,anchor,away]
    rw [post,Grids.supportRow,Finset.card_insert_of_notMem]
    · simp
    · intro clash
      have e : 9*root+4 = 9*root+5 := congrArg Prod.fst (Finset.mem_singleton.mp clash)
      omega

private def secondStage : Row := fullPhase \ Grids.chooseAnchors

theorem full_candidate_subset (f : Key) :
    Phase.candidate 8 (SplitSigns.split f) fullPhase ⊆ Grids.sourceRows f := by
  have start : Disjoint (Obligation.names SplitSigns.phase) (Obligation.names negativeMarks) := by decide
  have rest : Disjoint (Obligation.names Grids.chooseAnchors) (Obligation.names secondStage) := by decide
  have parts : fullPhase = Grids.chooseAnchors ∪ secondStage := by decide
  have eq : restrictPlan (SplitSigns.split f) fullPhase = restrictPlan (Obligation.reinforced f) fullPhase := by
    unfold fullPhase
    rw [← Paired.restrict_twice _ _ _ start,SplitSigns.restrict_phase_eq_reinforced,Paired.restrict_twice _ _ _ start]
  unfold Phase.candidate
  rw [eq,parts,← Paired.restrict_twice _ _ _ rest]
  exact Paired.compact_anchored_rows f secondStage (by decide) (by unfold Holds; decide) (by unfold Holds; decide)

end CanonicalResidual.InterfaceUnits

#print axioms CanonicalResidual.InterfaceUnits.full_restrict_wide
#print axioms CanonicalResidual.InterfaceUnits.full_candidate_subset
