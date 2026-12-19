import ResidualChoiceBundleLocal

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection

open ConflictTransversal ConflictTransversal.ClassRelaxation

abbrev Family := List (Group × List Bundle)

def Packable (cells : Family) : Prop :=
  ∃ pick : Group → Bundle,
    (∀ a ∈ cells, pick a.1 ∈ a.2) ∧
      ∀ a ∈ cells, ∀ b ∈ cells, a.1 ≠ b.1 → List.Disjoint (pick a.1) (pick b.1)

private theorem packable_family (q : Input) :
    Packable (family q) ↔
      ∃ pick : Group → Bundle,
        (∀ g ∈ groups q, pick g ∈ bundles q g) ∧
          ∀ g ∈ groups q, ∀ h ∈ groups q, g ≠ h → List.Disjoint (pick g) (pick h) := by
  constructor
  · rintro ⟨pick,offered,apart⟩
    exact ⟨pick,fun _ hg => offered _ (List.mem_map_of_mem hg),
      fun _ hg _ hh ne => apart _ (List.mem_map_of_mem hg) _ (List.mem_map_of_mem hh) ne⟩
  · rintro ⟨pick,offered,apart⟩
    refine ⟨pick,?_,?_⟩
    · intro a seen
      obtain ⟨g,found,rfl⟩ := List.mem_map.mp seen
      exact offered g found
    · intro a seen b found ne
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp seen
      obtain ⟨h,hh,rfl⟩ := List.mem_map.mp found
      exact apart g hg h hh ne

private theorem a_pair_shares_group {q : Input} (shape : Shape q) (checked : wellGrouped q = true)
    {pick : At q → OptionLabel} (valid : Valid (system q shape) pick)
    {i j : At q} {g h : Group} (hg : g ∈ groups q) (hh : h ∈ groups q)
    (seen : i.val ∈ rows g) (found : j.val ∈ rows h)
    (same : (pick i).2 = (pick j).2) : g = h := by
  by_cases equal : i = j
  · subst j
    exact unique_group checked hg hh seen found
  have beforeOrAfter := lt_or_gt_of_ne (fun h => equal (Fin.ext h) : i.val ≠ j.val)
  let a : Mark := (i.val,pick i)
  let b : Mark := (j.val,pick j)
  have aListed : a ∈ marked q := (marked_exact shape _).mpr ⟨i.isLt,valid.1 i⟩
  have bListed : b ∈ marked q := (marked_exact shape _).mpr ⟨j.isLt,valid.1 j⟩
  have no : ¬ Adjacent q.1.2 (pick i).1 (pick j).1 :=
    fun hit => valid.2 i j equal ⟨(valid.1 i).2.1,(valid.1 j).2.1,hit⟩
  rcases beforeOrAfter with before | after
  · have e : (a,b) ∈ pool q := pool_exact.mpr ⟨aListed,bListed,before,same,no⟩
    have scope := owner_in_groups e
    have p : i.val ∈ rows (owner (a,b)) := List.mem_cons_self
    have r : j.val ∈ rows (owner (a,b)) := by simp [owner,rows,a,b]
    exact (unique_group checked hg scope seen p).trans (unique_group checked scope hh r found)
  · have e : (b,a) ∈ pool q := pool_exact.mpr ⟨bListed,aListed,after,same.symm,fun h => no (Or.symm h)⟩
    have scope := owner_in_groups e
    have p : i.val ∈ rows (owner (b,a)) := by simp [owner,rows,a,b]
    have r : j.val ∈ rows (owner (b,a)) := List.mem_cons_self
    exact (unique_group checked hg scope seen p).trans (unique_group checked scope hh r found)

private theorem feasible_gives_bundles {q : Input} (shape : Shape q) (checked : wellGrouped q = true)
    {pick : At q → OptionLabel} (valid : Valid (system q shape) pick) : Packable (family q) := by
  classical
  let lift (i : Nat) : Mark := if h : i < q.1.1.length then (i,pick ⟨i,h⟩) else (0,(0,0),Sum.inl 0)
  have atIndex (i : At q) : lift i.val = (i.val,pick i) := by
    simp [lift,i.isLt]
  have existsLocal (g : Group) (hg : g ∈ groups q) :
      ∃ cs ∈ bundles q g, Realizes q g cs lift := by
    apply bundles_complete hg lift
    · intro i hi
      let r : At q := ⟨i,every_group_row_in_bounds shape hg i hi⟩
      change (lift r.val).1 = i ∧ lift r.val ∈ marked q
      rw [atIndex]
      exact ⟨rfl,(marked_exact shape _).mpr ⟨r.isLt,valid.1 r⟩⟩
    · intro i hi j hj different
      let r : At q := ⟨i,every_group_row_in_bounds shape hg i hi⟩
      let s : At q := ⟨j,every_group_row_in_bounds shape hg j hj⟩
      change ¬ Adjacent q.1.2 (lift r.val).2.1 (lift s.val).2.1
      rw [atIndex,atIndex]
      exact fun edge => valid.2 r s (fun same => different (congrArg Fin.val same))
        ⟨(valid.1 r).2.1,(valid.1 s).2.1,edge⟩
  let use (g : Group) : Bundle := if hg : g ∈ groups q then Classical.choose (existsLocal g hg) else []
  have properties (g : Group) (hg : g ∈ groups q) : use g ∈ bundles q g ∧ Realizes q g (use g) lift := by
    simpa only [use,dite_eq_left hg] using Classical.choose_spec (existsLocal g hg)
  apply (packable_family q).mpr
  refine ⟨use,fun g hg => (properties g hg).1,?_⟩
  intro g hg h hh different
  apply List.disjoint_left.mpr
  intro c inG inH
  obtain ⟨a,here,ca⟩ := ((properties g hg).2.2.2 c).mp inG
  obtain ⟨b,there,cb⟩ := ((properties h hh).2.2.2 c).mp inH
  let i : At q := ⟨a,every_group_row_in_bounds shape hg a here⟩
  let j : At q := ⟨b,every_group_row_in_bounds shape hh b there⟩
  have ca' : (lift i.val).2.2 = c := ca
  have cb' : (lift j.val).2.2 = c := cb
  rw [atIndex] at ca' cb'
  exact different (a_pair_shares_group shape checked valid hg hh here there (ca'.trans cb'.symm))

private theorem bundles_give_feasible {q : Input} (shape : Shape q) (packed : Packable (family q)) :
    HasTransversal q.1 := by
  classical
  obtain ⟨use,offered,apart⟩ := (packable_family q).mp packed
  let own (i : At q) : {g // g ∈ groups q} :=
    ⟨Classical.choose (all_rows_grouped q i.isLt),(Classical.choose_spec (all_rows_grouped q i.isLt)).1⟩
  have located (i : At q) : i.val ∈ rows (own i).val := (Classical.choose_spec (all_rows_grouped q i.isLt)).2
  have gives (g : {g // g ∈ groups q}) :=
    bundles_sound shape g.property (offered g.val g.property)
  let whereAt (g : {g // g ∈ groups q}) : Nat → Mark := Classical.choose (gives g)
  have info (g : {g // g ∈ groups q}) : Realizes q g.val (use g.val) (whereAt g) :=
    Classical.choose_spec (gives g)
  let locatedMark (i : At q) := whereAt (own i) i.val
  let pick (i : At q) := (locatedMark i).2
  have known (i : At q) : (locatedMark i).1 = i.val ∧ locatedMark i ∈ marked q :=
    (info (own i)).1 i.val (located i)
  have captured (i : At q) : (pick i).2 ∈ use (own i).val :=
    ((info (own i)).2.2 _).mpr ⟨i.val,located i,rfl⟩
  apply (valid_iff_transversal shape).mp
  refine ⟨pick,?_,?_⟩
  · intro i
    obtain ⟨inside,present⟩ := (marked_exact shape _).mp (known i).2
    exact Eq.mp (congrArg (fun r => (system q shape).offers r (pick i)) (Fin.ext (known i).1)) present
  · intro i j different edge
    by_cases same : own i = own j
    · have there : j.val ∈ rows (own i).val := same.symm ▸ located j
      have allowed := (info (own i)).2.1 i.val (located i) j.val there
        (fun eq => different (Fin.ext eq))
      exact allowed (by simpa only [pick,locatedMark,same] using edge.2.2)
    · have distinct : (own i).val ≠ (own j).val := fun h => same (Subtype.ext h)
      have disjoint := apart _ (own i).property _ (own j).property distinct
      have color : (pick i).2 = (pick j).2 := (system q shape).withinColor edge
      exact (List.disjoint_left.mp disjoint) (captured i) (color.symm ▸ captured j)

theorem family_exact {q : Input} (shape : Shape q) (checked : wellGrouped q = true) :
    Packable (family q) ↔ HasTransversal q.1 :=
  ⟨bundles_give_feasible shape,fun sat =>
    let ⟨_,valid⟩ := (valid_iff_transversal shape).mpr sat
    feasible_gives_bundles shape checked valid⟩


/-- Keep the color conflicts and number of choices, and discard the group owning each choice. -/
def Unlabeled (cells : Family) : Prop :=
  ∃ picked : List Bundle, picked.length = cells.length ∧
    picked ⊆ cells.flatMap Prod.snd ∧ picked.flatten.Nodup

theorem family_relaxes {q : Input} (packed : Packable (family q)) : Unlabeled (family q) := by
  obtain ⟨choose,offered,apart⟩ := (packable_family q).mp packed
  refine ⟨(groups q).map choose,by simp [family],?_,?_⟩
  · intro c listed
    obtain ⟨g,found,rfl⟩ := List.mem_map.mp listed
    exact List.mem_flatMap.mpr ⟨(g,bundles q g),List.mem_map_of_mem found,offered g found⟩
  · change ((groups q).flatMap choose).Nodup
    exact List.nodup_flatMap.mpr ⟨fun g hg => (bundles_small (offered g hg)).1,
      (groups_nodup q).imp_of_mem (fun hg hh ne => apart _ hg _ hh ne)⟩

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection
