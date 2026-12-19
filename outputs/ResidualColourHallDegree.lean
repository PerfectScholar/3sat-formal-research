import ResidualColourHallPeelRun
import ResidualColourHallMatching

namespace CanonicalResidual.ColourApexFold.ColourDomain.HallPeel

theorem removable_of_degree_lt_menu {q : State} {v : Nat} (loopFree : adjacent q.1 v v = false)
    (degree : (neighbourhood q.1 v).length < (colours q.2 v).length) : removable q v = true := by
  have paletteSub : (colours q.2 v).toFinset ⊆ palette.toFinset := by
    intro c used
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp used)).1
  have range (c : Nat) (used : c ∈ (colours q.2 v).toFinset) : c < 3 :=
    submenu_range (cs := palette) (by decide) (List.mem_toFinset.mp (paletteSub used))
  obtain ⟨menu,listed,same⟩ := submenu_complete range
  have distinct : (colours q.2 v).Nodup := (show palette.Nodup from by decide).filter _
  have width : menu.length = (colours q.2 v).length := by
    rw [← List.toFinset_card_of_nodup (submenu_nodup listed),same,List.toFinset_card_of_nodup distinct]
  have offersLe : (offers (q.2,neighbourhood q.1 v) menu).length ≤ (neighbourhood q.1 v).length :=
    List.length_filter_le ..
  refine removable_exact.mpr ⟨loopFree,menu,listed,fun c used => ?_,offersLe.trans_lt (width.symm ▸ degree)⟩
  have listedColour : c ∈ colours q.2 v := List.mem_toFinset.mp (same ▸ List.mem_toFinset.mpr used)
  exact (mem_colours (submenu_range listed used)).mp listedColour

def Full (q : State) : Prop := ∀ v ∈ q.1.1,∀ c < 3,(v,c) ∈ q.2

theorem full_iff_low_degree {q : State} (full : Full q) {v : Nat} (live : v ∈ q.1.1) :
    removable q v = true ↔ adjacent q.1 v v = false ∧ (neighbourhood q.1 v).length < 3 := by
  constructor
  · intro erase
    obtain ⟨loop,cs,used,allowed,short⟩ := removable_exact.mp erase
    have nonempty : cs ≠ [] := by
      intro h
      simp [h] at short
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ nonempty
    have every : offers (q.2,neighbourhood q.1 v) cs = neighbourhood q.1 v :=
      List.filter_eq_self.mpr (fun u hu =>
        List.any_eq_true.mpr ⟨c,hc,List.contains_iff_mem.mpr
          (full u (mem_neighbourhood.mp hu).1 c (submenu_range used hc))⟩)
    have small : cs.toFinset ⊆ palette.toFinset := by
      intro d hd
      have little := submenu_range used (List.mem_toFinset.mp hd)
      apply List.mem_toFinset.mpr
      interval_cases d <;> decide
    have cap := Finset.card_le_card small
    rw [List.toFinset_card_of_nodup (submenu_nodup used),
      List.toFinset_card_of_nodup (show palette.Nodup from by decide)] at cap
    exact ⟨loop,(every ▸ short).trans_le cap⟩
  · rintro ⟨loop,degree⟩
    have all : colours q.2 v = palette := List.filter_eq_self.mpr (fun c hc =>
      List.contains_iff_mem.mpr (full v live c (submenu_range (cs := palette) (by decide) hc)))
    apply removable_of_degree_lt_menu loop
    rw [all]
    exact degree

theorem initialise_is_full (g : Graph) : Full (g,initialise g) := by
  intro v hv c hc
  apply List.mem_flatMap.mpr
  refine ⟨v,hv,List.mem_map_of_mem ?_⟩
  interval_cases c <;> decide

def DegreeCore (g : Graph) (xs : List Nat) : Prop :=
  xs ⊆ g.1 ∧ ∀ v ∈ xs,3 ≤ (neighbourhood (induce g xs) v).length

theorem stable_full_iff_degree_core {g : Graph} {xs : List Nat}
    (loopless : ∀ v ∈ g.1,adjacent g v v = false) :
    StableInside (g,initialise g) xs ↔ DegreeCore g xs := by
  have localIff (sub : xs ⊆ g.1) (v : Nat) (live : v ∈ xs) :
      removable (induce g xs,initialise g) v = true ↔ (neighbourhood (induce g xs) v).length < 3 := by
    have full : Full (induce g xs,initialise g) := fun u hu c low => initialise_is_full g u (sub hu) c low
    have noLoop := (induced_adjacent (g := g) live live).trans (loopless v (sub live))
    exact (full_iff_low_degree full live).trans (and_iff_right noLoop)
  constructor
  · rintro ⟨sub,stable⟩
    exact ⟨sub,fun v inList => Nat.le_of_not_gt (fun h =>
      Bool.false_ne_true ((stable v inList).symm.trans ((localIff sub v inList).mpr h)))⟩
  · rintro ⟨sub,degree⟩
    exact ⟨sub,fun v inList => Bool.eq_false_iff.mpr (fun h =>
      (Nat.not_lt_of_ge (degree v inList)) ((localIff sub v inList).mp h))⟩

theorem survivors_is_greatest_degree_core (g : Graph) (loopless : ∀ v ∈ g.1,adjacent g v v = false) :
    DegreeCore g (survivors (g,initialise g)) ∧
      ∀ xs,DegreeCore g xs → xs ⊆ survivors (g,initialise g) := by
  obtain ⟨fixed,largest⟩ := survivors_greatest (g,initialise g)
  exact ⟨(stable_full_iff_degree_core loopless).mp fixed,
    fun xs h => largest xs ((stable_full_iff_degree_core loopless).mpr h)⟩

end CanonicalResidual.ColourApexFold.ColourDomain.HallPeel
