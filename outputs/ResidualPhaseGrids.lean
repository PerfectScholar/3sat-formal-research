import ResidualPhaseProjection
import ResidualSeedBarrier

/-! After the two shared anchors are set, the old grid repair is
independent at each remaining source name. -/
namespace CanonicalResidual.Phase.Grids

open Cslib.Logic.PL Finset GridBarrier

def chooseAnchors : Row := {(0,true),(9,true)}

def rest (f : Key) : Key := restrictPlan (Obligation.reinforced f) chooseAnchors

def sourceRows (f : Key) : Key := rename scale (rename Separator.offsetRoot f)

private theorem named_anchors : Obligation.names chooseAnchors = ({0,9} : Finset Nat) := by decide

private theorem anchor_consistent : ¬ Tautological chooseAnchors := by decide

def supportRow (r : Nat) : Row := {(shift r 4,true),(shift r 5,true)}

def tile (r : Nat) : Key :=
  restrictPlan (gridOf balancedShape r) chooseAnchors ∪ {supportRow r}

private theorem filter_guard {a r : Nat} (source : 2 ≤ r) (anchor : a = 0 ∨ a = 9) :
    (Obligation.guard a r).filter (fun l => l.1 ∉ Obligation.names chooseAnchors) = supportRow r := by
  have far4 : 18 ≤ shift r 4 := by change 18 ≤ 9*r+4; omega
  have far5 : 18 ≤ shift r 5 := by change 18 ≤ 9*r+5; omega
  have away (v : Nat) (h : 18 ≤ v) : v ∉ Obligation.names chooseAnchors := by
    rw [named_anchors]
    have a : v ≠ 0 := by omega
    have b : v ≠ 9 := by omega
    simp [a,b]
  have seen : a ∈ Obligation.names chooseAnchors := by rw [named_anchors]; simpa using anchor
  simp [Obligation.guard,supportRow,Finset.filter_insert,Finset.filter_singleton,seen,away _ far4,away _ far5]

theorem source_literal {f : Key} {row : Row} (here : row ∈ sourceRows f) {l : Literal Nat}
    (present : l ∈ row) : ∃ v : Nat, l.1 = 9*(v+2) := by
  obtain ⟨q,hq,rfl⟩ := mem_rename.mp here
  obtain ⟨original,_,rfl⟩ := mem_rename.mp hq
  obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp present
  obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hr
  exact ⟨w.1,rfl⟩

theorem classifies {f : Key} {row : Row} (present : row ∈ rest f) :
    row ∈ sourceRows f ∨ ∃ r : Nat, row ∈ tile r := by
  obtain ⟨c,hc,disjoint,rfl⟩ := mem_restrictPlan.mp present
  have notAnchor : (0,true) ∉ c :=
    fun seen => Finset.disjoint_left.mp disjoint seen (by decide : (0,true) ∈ chooseAnchors)
  rcases Finset.mem_union.mp hc with anchored | pressure
  · rcases Finset.mem_union.mp anchored with base | links
    · rcases Finset.mem_union.mp base with marker | blocks
      · obtain ⟨q,hq,rfl⟩ := mem_rename.mp marker
        rcases Finset.mem_union.mp hq with original | seed
        · have core : q.map (litMap scale) ∈ sourceRows f := mem_rename.mpr ⟨q,original,rfl⟩
          have keeps : (q.map (litMap scale)).filter (fun l => l.1 ∉ Obligation.names chooseAnchors) =
              q.map (litMap scale) := Finset.filter_true_of_mem (by
                intro l seen
                obtain ⟨v,eq⟩ := source_literal core seen
                have a : l.1 ≠ 0 := by omega
                have b : l.1 ≠ 9 := by omega
                simp [named_anchors,a,b])
          exact Or.inl (keeps.symm ▸ core)
        · obtain rfl := Finset.mem_singleton.mp seed
          exact (notAnchor ((mem_mapped_lit scale 0 true).mpr (by decide))).elim
      · obtain ⟨r,_,block⟩ := Finset.mem_biUnion.mp blocks
        exact Or.inr ⟨r,Finset.mem_union_left _ (mem_restrictPlan.mpr ⟨c,block,disjoint,rfl⟩)⟩
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp links
      exact (notAnchor (by simp [Separator.link])).elim
  · rcases Finset.mem_union.mp pressure with neg | covered
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp neg
      exact (notAnchor (by simp [Obligation.negativeLink])).elim
    · obtain ⟨r,used,form⟩ := Finset.mem_biUnion.mp covered
      have shape : ∃ a, (a = 0 ∨ a = 9) ∧ c = Obligation.guard a r := by
        rcases Finset.mem_insert.mp form with first | last
        · exact ⟨0,Or.inl rfl,first⟩
        · exact ⟨9,Or.inr rfl,Finset.mem_singleton.mp last⟩
      obtain ⟨a,sa,rfl⟩ := shape
      exact Or.inr ⟨r,Finset.mem_union_right _ (Finset.mem_singleton.mpr
        (filter_guard (Obligation.sourceRoots_ge used) sa))⟩

theorem band {r : Nat} {row : Row} (part : row ∈ tile r) :
    ∀ l ∈ row, 9*r ≤ l.1 ∧ l.1 < 9*r+9 := by
  intro l seen
  rcases Finset.mem_union.mp part with grid | pair
  · obtain ⟨old,oldIn,_,rfl⟩ := mem_restrictPlan.mp grid
    exact (grid_row_info oldIn).2 l (Finset.mem_filter.mp seen).1
  · obtain rfl := Finset.mem_singleton.mp pair
    rcases Finset.mem_insert.mp seen with first | last
    · subst l
      change 9*r ≤ 9*r+4 ∧ 9*r+4 < 9*r+9
      omega
    · obtain rfl := Finset.mem_singleton.mp last
      change 9*r ≤ 9*r+5 ∧ 9*r+5 < 9*r+9
      omega

theorem has_private {r : Nat} {row : Row} (part : row ∈ tile r) :
    ∃ l ∈ row, 9*r < l.1 ∧ l.1 < 9*r+9 := by
  rcases Finset.mem_union.mp part with grid | pair
  · obtain ⟨old,present,_,rfl⟩ := mem_restrictPlan.mp grid
    obtain ⟨base,hb,rfl⟩ := mem_rename.mp present
    have has : ∀ row ∈ balancedRows, ∃ l ∈ row, 0 < l.1 ∧ l.1 < 9 := by decide
    obtain ⟨l,hl,lower,upper⟩ := has _ hb
    let moved := litMap (shift r) l
    have lo : 9*r < moved.1 := by change 9*r < 9*r+l.1; omega
    have hi : moved.1 < 9*r+9 := by change 9*r+l.1 < 9*r+9; omega
    have away : moved.1 ∉ Obligation.names chooseAnchors := by
      rw [named_anchors]
      have a : moved.1 ≠ 0 := by omega
      have b : moved.1 ≠ 9 := by omega
      simp [a,b]
    exact ⟨moved,Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨l,hl,rfl⟩,away⟩,lo,hi⟩
  · obtain rfl := Finset.mem_singleton.mp pair
    refine ⟨(shift r 4,true),by simp [supportRow],?_⟩
    change 9*r < 9*r+4 ∧ 9*r+4 < 9*r+9
    omega

def extendRoot (r : Nat) (b : Bool) (n : Nat) : Bool :=
  if n = r ∧ 2 ≤ r then b else true

theorem local_model (r : Nat) (b : Bool) :
    Holds (extended (extendRoot r b)) (tile r) := by
  let e := extendRoot r b
  have notZero : ¬ (0 = r ∧ 2 ≤ r) := by omega
  have notOne : ¬ (1 = r ∧ 2 ≤ r) := by omega
  have zero : extended e 0 = true := (extended_scale e 0).trans (by simp only [e,extendRoot,ite_eq_right notZero])
  have nine : extended e 9 = true := (extended_scale e 1).trans (by simp only [e,extendRoot,ite_eq_right notOne])
  have same : Obligation.overwrite chooseAnchors (extended e) = extended e := by
    funext v
    by_cases h : v ∈ Obligation.names chooseAnchors
    · rw [named_anchors] at h
      rcases Finset.mem_insert.mp h with rfl | last
      · exact (Obligation.overwrite_lit anchor_consistent (by decide : (0,true) ∈ chooseAnchors) _).trans zero.symm
      · obtain rfl := Finset.mem_singleton.mp last
        exact (Obligation.overwrite_lit anchor_consistent (by decide : (9,true) ∈ chooseAnchors) _).trans nine.symm
    · simp [Obligation.overwrite,h]
  have model : Holds (extended e) (gridOf balancedShape r) := by
    apply (holds_rename (shift r) _ _).mpr
    intro c used
    obtain ⟨l,hl,value⟩ := balancedShape.model (e r) c used
    have small := (balancedShape.rowInfo c used).2 l hl
    have same : extended e (shift r l.1) = gridAssignment (e r) l.1 := by
      change gridAssignment (e ((9*r+l.1)/9)) ((9*r+l.1)%9) = _
      rw [show (9*r+l.1)/9 = r by omega,show (9*r+l.1)%9 = l.1 by omega]
    exact ⟨l,hl,same.trans value⟩
  have post : Holds (extended e) (restrictPlan (gridOf balancedShape r) chooseAnchors) :=
    (holds_restrictPlan _ _ _ anchor_consistent).mpr (same.symm ▸ model)
  intro row seen
  rcases Finset.mem_union.mp seen with grid | pair
  · exact post row grid
  · obtain rfl := Finset.mem_singleton.mp pair
    have digit (i : Nat) (small : i < 9) : extended e (shift r i) = gridAssignment (e r) i := by
      change gridAssignment (e ((9*r+i)/9)) ((9*r+i)%9) = _
      rw [show (9*r+i)/9 = r by omega,show (9*r+i)%9 = i by omega]
    have choice : ∀ s, gridAssignment s 4 = true ∨ gridAssignment s 5 = true := by decide
    rcases choice (e r) with h | h
    · exact ⟨(shift r 4,true),by simp [supportRow],(digit 4 (by decide)).trans h⟩
    · exact ⟨(shift r 5,true),by simp [supportRow],(digit 5 (by decide)).trans h⟩

private def inside (f : Key) (r : Nat) : Finset Nat := vars (rest f) ∩ Finset.Ioo (9*r) (9*r+9)

private def fence (f : Key) (r : Nat) : Finset Nat := vars (rest f) ∩ {9*r}

private theorem touched_tile {f : Key} {r : Nat} {row : Row}
    (touches : row ∈ touched (rest f) (inside f r)) : row ∈ tile r := by
  obtain ⟨present,l,hl,name⟩ := mem_touched.mp touches
  obtain ⟨lower,upper⟩ := Finset.mem_Ioo.mp (Finset.mem_inter.mp name).2
  rcases classifies present with original | ⟨s,tileS⟩
  · obtain ⟨v,exactName⟩ := source_literal original hl
    omega
  · have ⟨low,high⟩ := band tileS l hl
    have eq : s = r := by omega
    exact eq ▸ tileS

private theorem inside_ok (f : Key) (r : Nat) (nonempty : (inside f r).Nonempty) :
    Separator.cutCheck 8 (rest f) (fence f r) (inside f r) = true := by
  have distinct : Disjoint (inside f r) (fence f r) := by
    apply Finset.disjoint_left.mpr
    intro v inI inF
    have low := (Finset.mem_Ioo.mp (Finset.mem_inter.mp inI).2).1
    have same := Finset.mem_singleton.mp (Finset.mem_inter.mp inF).2
    omega
  have size : (inside f r).card ≤ 8 := by
    have cap : (inside f r).card ≤ (Finset.Ioo (9*r) (9*r+9)).card :=
      Finset.card_le_card (Finset.inter_subset_right : inside f r ⊆ Finset.Ioo (9*r) (9*r+9))
    rw [Nat.card_Ioo] at cap
    omega
  have closed : Separator.IsBoundary (rest f) (fence f r) (inside f r) := by
    intro v seen
    obtain ⟨row,present,s,lit⟩ := mem_vars.mp seen
    have bounds := band (touched_tile present) (v,s) lit
    have active := mem_vars.mpr ⟨row,(mem_touched.mp present).1,s,lit⟩
    by_cases eq : v = 9*r
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨active,Finset.mem_singleton.mpr eq⟩)
    · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨active,Finset.mem_Ioo.mpr ?_⟩)
      exact ⟨by omega,bounds.2⟩
  apply Separator.cutCheck_iff.mpr ⟨nonempty,Finset.inter_subset_left,distinct,size,closed,?_⟩
  intro bits allowed
  let b := decide (9*r ∈ bits)
  let value := extended (extendRoot r b)
  let localBits := (inside f r).filter fun v => value v = true
  refine ⟨localBits,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
  intro row present
  obtain ⟨l,hl,sat⟩ := local_model r b row (touched_tile present)
  have active : l.1 ∈ vars (rest f) := mem_vars.mpr ⟨row,(mem_touched.mp present).1,l.2,hl⟩
  refine ⟨l,hl,?_⟩
  by_cases selected : l.1 ∈ inside f r
  · have offFence : l.1 ∉ bits := fun h =>
      Finset.disjoint_left.mp distinct selected (Finset.mem_powerset.mp allowed h)
    simpa only [localBits,Finset.mem_union,Finset.mem_filter,selected,offFence,
      true_and,or_false,Bool.decide_eq_true] using sat
  · have isFence := (Finset.mem_union.mp (closed (mem_vars.mpr ⟨row,present,l.2,hl⟩))).resolve_left selected
    have rootName : l.1 = 9*r := Finset.mem_singleton.mp (Finset.mem_inter.mp isFence).2
    have live : l.1 ∉ Obligation.names chooseAnchors := (Finset.mem_sdiff.mp (vars_restrictPlan _ _ active)).2
    have source : 2 ≤ r := by
      rw [named_anchors,rootName] at live
      by_contra no
      have r01 : r = 0 ∨ r = 1 := by omega
      rcases r01 with rfl | rfl <;> simp at live
    have rootVal : value l.1 = b := by
      rw [rootName]
      exact (extended_scale _ r).trans (by simp [extendRoot,source])
    have absent : 9*r ∉ inside f r := fun h => selected (rootName.symm ▸ h)
    simpa only [localBits,Finset.mem_union,Finset.mem_filter,rootName,absent,false_and,false_or,b]
      using rootVal.symm.trans sat

theorem candidate_subset_source (f : Key) : candidate 8 (Obligation.reinforced f) chooseAnchors ⊆ sourceRows f := by
  intro row kept
  have original : row ∈ rest f := (Finset.mem_sdiff.mp kept).1
  rcases classifies original with found | ⟨r,part⟩
  · exact found
  · obtain ⟨l,hl,lower,upper⟩ := has_private part
    have active := mem_vars.mpr ⟨row,original,l.2,hl⟩
    have member : l.1 ∈ inside f r :=
      Finset.mem_inter.mpr ⟨active,Finset.mem_Ioo.mpr ⟨lower,upper⟩⟩
    have small : (fence f r).card ≤ 1 :=
      (Finset.card_le_card (Finset.inter_subset_right : fence f r ⊆ {9*r})).trans (by simp)
    have seen := Separator.valid_cut_included (Finset.inter_subset_left : fence f r ⊆ vars (rest f))
      small (inside_ok f r ⟨l.1,member⟩) member
    exact ((Finset.mem_sdiff.mp kept).2 (mem_touched.mpr ⟨original,l,hl,seen⟩)).elim

theorem sourceRows_included (f : Key) : sourceRows f ⊆ Obligation.reinforced f := by
  intro row included
  obtain ⟨r,hr,rfl⟩ := mem_rename.mp included
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (mem_rename.mpr ⟨r,Finset.mem_union_left _ hr,rfl⟩)))

theorem anchor_phase_certified (f : Key) :
    check 8 (Obligation.reinforced f) chooseAnchors = some (candidate 8 (Obligation.reinforced f) chooseAnchors) := by
  have covers : Covers (candidate 8 (Obligation.reinforced f) chooseAnchors) (Obligation.reinforced f) := by
    intro row h
    exact ⟨row,sourceRows_included f (candidate_subset_source f h),Finset.Subset.refl _⟩
  have active : 0 ∈ vars (Obligation.reinforced f) := by
    rw [Obligation.reinforced_vars]
    exact Separator.range_in_base f (by decide)
  have remains := (Separator.vars_mono (Separator.compact_subset 8 (rest f))).trans
    (vars_restrictPlan (Obligation.reinforced f) chooseAnchors)
  have enum : vars (candidate 8 (Obligation.reinforced f) chooseAnchors) ⊆
      (vars (Obligation.reinforced f)).erase 0 := by
    intro v used
    obtain ⟨old,away⟩ := Finset.mem_sdiff.mp (remains used)
    exact Finset.mem_erase.mpr ⟨fun eq => away (eq.symm ▸ (by decide : 0 ∈ Obligation.names chooseAnchors)),old⟩
  have desc := (Finset.card_le_card enum).trans_lt (Finset.card_erase_lt_of_mem active)
  simp [check,anchor_consistent,covers,desc]

theorem first_reinforced_exists (f : Key) : ∃ g, first 8 (Obligation.reinforced f) = some g := by
  have active (v : Nat) (small : v < 18) : v ∈ vars (Obligation.reinforced f) := by
    rw [Obligation.reinforced_vars]
    exact Separator.range_in_base f (Finset.mem_range.mpr small)
  have picked : chooseAnchors ∈ plans (Obligation.reinforced f) :=
    plans_pair (l := (0,true)) (r := (9,true)) (active 0 (by decide)) (active 9 (by decide))
  cases status : first 8 (Obligation.reinforced f) with
  | some g => exact ⟨g,rfl⟩
  | none =>
    have none := List.findSome?_eq_none_iff.mp status chooseAnchors picked
    rw [anchor_phase_certified] at none
    contradiction

end CanonicalResidual.Phase.Grids

#print axioms CanonicalResidual.Phase.Grids.anchor_phase_certified
#print axioms CanonicalResidual.Phase.Grids.first_reinforced_exists
