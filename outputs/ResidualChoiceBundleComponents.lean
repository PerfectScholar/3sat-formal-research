import ResidualChoiceBundleSelection

/-! Merge resource-connected groups before any choice search. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components

open ConflictTransversal.ClassRelaxation

abbrev Cell := Group × List Bundle

def resources (cells : Family) : List Color := cells.flatMap (fun a => a.2.flatten)

def touches (localCell : Cell) (cells : Family) : Bool :=
  localCell.2.flatten.any (resources cells).contains

def merge (blocks : List Family) (localCell : Cell) : List Family :=
  (localCell :: (blocks.filter (touches localCell)).flatten) ::
    blocks.filter (fun block => !touches localCell block)

def components (cells : Family) : List Family := cells.foldl merge []

private theorem resources_member {cells : Family} {a : Cell} {b : Bundle} {c : Color}
    (seen : a ∈ cells) (offered : b ∈ a.2) (used : c ∈ b) : c ∈ resources cells :=
  List.mem_flatMap.mpr ⟨a,seen,List.mem_flatten.mpr ⟨b,offered,used⟩⟩

private theorem touches_iff {a : Cell} {block : Family} :
    touches a block = true ↔ ∃ c ∈ a.2.flatten, c ∈ resources block := by
  simp only [touches,List.any_eq_true,List.contains_iff_mem]

theorem merge_perm (blocks : List Family) (a : Cell) :
    (merge blocks a).flatten.Perm (a :: blocks.flatten) := by
  have order := (List.filter_append_perm (touches a) blocks).flatten
  simpa only [merge,List.flatten_cons,List.cons_append,List.flatten_append] using order.cons a

theorem fold_perm (cells : Family) (blocks : List Family) :
    (cells.foldl merge blocks).flatten.Perm (blocks.flatten ++ cells) := by
  induction cells generalizing blocks with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons]
    refine (ih (merge blocks a)).trans ?_
    have put := (merge_perm blocks a).trans (List.perm_append_comm (l₁ := [a]) (l₂ := blocks.flatten))
    simpa only [List.append_assoc,List.singleton_append] using put.append_right rest

theorem components_perm (cells : Family) : (components cells).flatten.Perm cells := by
  simpa [components] using fold_perm cells []

private theorem separated_lookup {blocks : List Family}
    (apart : blocks.Pairwise (fun a b => List.Disjoint (resources a) (resources b)))
    {a b : Family} (hx : a ∈ blocks) (hy : b ∈ blocks) (different : a ≠ b) :
    List.Disjoint (resources a) (resources b) := by
  obtain ⟨i,atI,first⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,atJ,second⟩ := List.mem_iff_getElem.mp hy
  have ne : i ≠ j := by
    intro same
    subst j
    exact different (first.symm.trans second)
  rcases lt_or_gt_of_ne ne with ij | ji
  · simpa only [first,second] using apart.rel_getElem_of_lt atI atJ ij
  · have d := apart.rel_getElem_of_lt atJ atI ji
    rw [second,first] at d
    exact List.disjoint_comm.mp d

theorem merge_separated (blocks : List Family) (a : Cell)
    (apart : blocks.Pairwise (fun x y => List.Disjoint (resources x) (resources y))) :
    (merge blocks a).Pairwise (fun x y => List.Disjoint (resources x) (resources y)) := by
  apply List.pairwise_cons.mpr
  refine ⟨?_,apart.sublist List.filter_sublist⟩
  intro block remaining
  obtain ⟨hb,flag⟩ := List.mem_filter.mp remaining
  have no : touches a block ≠ true := by simpa only [Bool.not_eq_true',Bool.eq_false_iff] using flag
  apply List.disjoint_left.mpr
  intro c incoming existing
  obtain ⟨h,listed,used⟩ := List.mem_flatMap.mp incoming
  rcases List.mem_cons.mp listed with rfl | other
  · exact no (touches_iff.mpr ⟨c,used,existing⟩)
  · obtain ⟨linked,picked,inLinked⟩ := List.mem_flatten.mp other
    obtain ⟨hl,yes⟩ := List.mem_filter.mp picked
    have different : linked ≠ block := fun eq => no (eq ▸ yes)
    have between := separated_lookup apart hl hb different
    exact (List.disjoint_left.mp between) (List.mem_flatMap.mpr ⟨h,inLinked,used⟩) existing

theorem fold_separated (cells : Family) (blocks : List Family)
    (apart : blocks.Pairwise (fun x y => List.Disjoint (resources x) (resources y))) :
    (cells.foldl merge blocks).Pairwise (fun x y => List.Disjoint (resources x) (resources y)) := by
  induction cells generalizing blocks with
  | nil => exact apart
  | cons a rest ih =>
    exact ih (merge blocks a) (merge_separated blocks a apart)

theorem components_separated (cells : Family) :
    (components cells).Pairwise (fun x y => List.Disjoint (resources x) (resources y)) :=
  fold_separated cells [] List.Pairwise.nil

theorem packable_perm {a b : Family} (same : a.Perm b) : Packable a ↔ Packable b := by
  have rewrite (use : Group → Bundle) :
      (∀ cell ∈ a, use cell.1 ∈ cell.2) ∧
        (∀ x ∈ a, ∀ y ∈ a, x.1 ≠ y.1 → List.Disjoint (use x.1) (use y.1)) ↔
      (∀ cell ∈ b, use cell.1 ∈ cell.2) ∧
        (∀ x ∈ b, ∀ y ∈ b, x.1 ≠ y.1 → List.Disjoint (use x.1) (use y.1)) := by
    simp only [same.mem_iff]
  exact exists_congr rewrite

private theorem append_exact {left right : Family}
    (keys : List.Disjoint (left.map Prod.fst) (right.map Prod.fst))
    (apart : List.Disjoint (resources left) (resources right)) :
    Packable (left ++ right) ↔ Packable left ∧ Packable right := by
  constructor
  · rintro ⟨pick,selected,independent⟩
    exact ⟨⟨pick,fun a ha => selected a (List.mem_append_left _ ha),
      fun a ha b hb ne => independent a (List.mem_append_left _ ha) b (List.mem_append_left _ hb) ne⟩,
      ⟨pick,fun a ha => selected a (List.mem_append_right _ ha),
        fun a ha b hb ne => independent a (List.mem_append_right _ ha) b (List.mem_append_right _ hb) ne⟩⟩
  · rintro ⟨⟨a,first,apartA⟩,⟨b,second,apartB⟩⟩
    classical
    let use (g : Group) := if g ∈ left.map Prod.fst then a g else b g
    have useLeft {p : Cell} (seen : p ∈ left) : use p.1 = a p.1 :=
      ite_eq_left (List.mem_map_of_mem seen)
    have useRight {p : Cell} (found : p ∈ right) : use p.1 = b p.1 :=
      ite_eq_right (fun h => (List.disjoint_left.mp keys) h (List.mem_map_of_mem found))
    have cross {p q : Cell} (seen : p ∈ left) (found : q ∈ right) : List.Disjoint (a p.1) (b q.1) :=
      List.disjoint_left.mpr fun _ hp hq => (List.disjoint_left.mp apart)
        (resources_member seen (first p seen) hp) (resources_member found (second q found) hq)
    refine ⟨use,?_,?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with l | r
      · rw [useLeft l]; exact first p l
      · rw [useRight r]; exact second p r
    · intro p hp q hq ne
      rcases List.mem_append.mp hp with pL | pR <;> rcases List.mem_append.mp hq with qL | qR
      · rw [useLeft pL,useLeft qL]; exact apartA p pL q qL ne
      · rw [useLeft pL,useRight qR]; exact cross pL qR
      · rw [useRight pR,useLeft qL]; exact List.disjoint_comm.mp (cross qL pR)
      · rw [useRight pR,useRight qR]; exact apartB p pR q qR ne

private theorem flatten_exact (blocks : List Family)
    (unique : (blocks.flatten.map Prod.fst).Nodup)
    (apart : blocks.Pairwise (fun x y => List.Disjoint (resources x) (resources y))) :
    Packable blocks.flatten ↔ ∀ block ∈ blocks, Packable block := by
  induction blocks with
  | nil =>
    exact ⟨fun _ b h => False.elim (List.not_mem_nil h),fun _ => ⟨fun _ => [],by simp,by simp⟩⟩
  | cons a rest ih =>
    obtain ⟨links,tail⟩ := List.pairwise_cons.mp apart
    have keys : (a.map Prod.fst).Nodup ∧ (rest.flatten.map Prod.fst).Nodup ∧
        List.Disjoint (a.map Prod.fst) (rest.flatten.map Prod.fst) :=
      List.nodup_append'.mp (by simpa only [List.flatten_cons,List.map_append] using unique)
    have sep : List.Disjoint (resources a) (resources rest.flatten) := by
      apply List.disjoint_left.mpr
      intro c here there
      obtain ⟨g,placed,color⟩ := List.mem_flatMap.mp there
      obtain ⟨b,stored,inside⟩ := List.mem_flatten.mp placed
      exact (List.disjoint_left.mp (links b stored)) here (List.mem_flatMap.mpr ⟨g,inside,color⟩)
    rw [List.flatten_cons,append_exact keys.2.2 sep,ih keys.2.1 tail]
    exact ⟨fun ⟨p,q⟩ block found => by
      rcases List.mem_cons.mp found with rfl | found
      · exact p
      · exact q block found,
      fun h => ⟨h a List.mem_cons_self,fun block found => h block (List.mem_cons_of_mem _ found)⟩⟩

theorem components_exact {cells : Family} (unique : (cells.map Prod.fst).Nodup) :
    Packable cells ↔ ∀ block ∈ components cells, Packable block := by
  have preserved := components_perm cells
  have distinct : ((components cells).flatten.map Prod.fst).Nodup :=
    (preserved.map Prod.fst).nodup_iff.mpr unique
  exact (packable_perm preserved).symm.trans
    (flatten_exact (components cells) distinct (components_separated cells))

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components
