import ResidualChoiceBundleReduction

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Support

open ConflictTransversal.ClassRelaxation
open Interface (Cell)

def compatible (b d : Bundle) : Bool := b.all (fun c => !d.contains c)

def supported (cells : Family) (g : Group) (b : Bundle) : Bool :=
  cells.all (fun a => (a.1 == g) || a.2.any (compatible b))

def prune (cells : Family) : Family :=
  cells.map (fun a => (a.1,a.2.filter (supported cells a.1)))

def step (cells : Family) : Family := prune (Interface.step cells)

theorem compatible_exact (b d : Bundle) : compatible b d = true ↔ b.Disjoint d := by
  simp only [compatible,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  exact ⟨fun disjoint => List.disjoint_left.mpr (fun _ hb hd => disjoint _ hb (List.contains_iff_mem.mpr hd)),
    fun disjoint _ hb hd => (List.disjoint_left.mp disjoint) hb (List.contains_iff_mem.mp hd)⟩

theorem supported_exact (cells : Family) (g : Group) (b : Bundle) :
    supported cells g b = true ↔
      ∀ a ∈ cells, a.1 ≠ g → ∃ d ∈ a.2, b.Disjoint d := by
  simp only [supported,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,compatible_exact]
  constructor
  · intro h a ha different
    exact (h a ha).resolve_left different
  · intro h a ha
    by_cases same : a.1 = g
    · exact Or.inl same
    · exact Or.inr (h a ha same)

theorem prune_keys (cells : Family) : (prune cells).map Prod.fst = cells.map Prod.fst := by
  simp [prune,Function.comp_def]

theorem prune_exact (cells : Family) : Packable (prune cells) ↔ Packable cells := by
  constructor
  · rintro ⟨pick,chosen,apart⟩
    have offered (a : Cell) (ha : a ∈ cells) : pick a.1 ∈ a.2.filter (supported cells a.1) :=
      chosen _ (List.mem_map_of_mem ha)
    refine ⟨pick,fun a ha => (List.mem_filter.mp (offered a ha)).1,?_⟩
    intro a ha d hd ne
    exact apart (a.1,a.2.filter (supported cells a.1)) (List.mem_map_of_mem ha)
      (d.1,d.2.filter (supported cells d.1)) (List.mem_map_of_mem hd) ne
  · rintro ⟨pick,chosen,apart⟩
    refine ⟨pick,?_,?_⟩
    · intro a ha
      obtain ⟨original,found,rfl⟩ := List.mem_map.mp ha
      refine List.mem_filter.mpr ⟨chosen original found,(supported_exact _ _ _).mpr ?_⟩
      intro other seen ne
      exact ⟨pick other.1,chosen other seen,apart original found other seen (Ne.symm ne)⟩
    · intro a ha d hd ne
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hd
      exact apart x hx y hy ne

theorem prune_fixed_iff (cells : Family) :
    prune cells = cells ↔
      ∀ a ∈ cells, ∀ b ∈ a.2, ∀ d ∈ cells, d.1 ≠ a.1 → ∃ e ∈ d.2, b.Disjoint e := by
  have edits (a : Cell) : a.2.filter (supported cells a.1) = a.2 ↔
      ∀ b ∈ a.2, ∀ d ∈ cells, d.1 ≠ a.1 → ∃ e ∈ d.2, b.Disjoint e := by
    rw [List.filter_eq_self]
    simp only [supported_exact]
  have editsMap : prune cells = cells ↔
      ∀ a ∈ cells, (a.1,a.2.filter (supported cells a.1)) = a := by
    unfold prune
    conv_lhs => rhs; rw [← List.map_id cells]
    exact List.map_eq_map_iff
  rw [editsMap]
  exact ⟨fun h a ha => (edits a).mp (congrArg Prod.snd (h a ha)),
    fun h a ha => Prod.ext rfl ((edits a).mpr (h a ha))⟩

theorem step_keys (cells : Family) : (step cells).map Prod.fst = cells.map Prod.fst := by
  rw [step,prune_keys,Interface.step_keys]

theorem step_exact {cells : Family} (unique : (cells.map Prod.fst).Nodup) :
    Packable (step cells) ↔ Packable cells :=
  (prune_exact (Interface.step cells)).trans (Interface.step_exact unique)

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Support
