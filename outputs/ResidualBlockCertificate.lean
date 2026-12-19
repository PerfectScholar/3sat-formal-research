import ResidualResolution

/-! A minimal resolvent persists when no outside row can subsume it. -/
namespace CanonicalResidual

open Cslib.Logic.PL Finset

def pivotRegion (v : Nat) (row : Row) : Row := insert (v, true) (insert (v, false) row)

private theorem pivotRegion_contains (v : Nat) (r : Row) : r ⊆ pivotRegion v r := by
  intro l hl
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl)

private theorem subset_pivotRegion {c r : Row} {v : Nat}
    (sub : c.filter (fun l => l.1 ≠ v) ⊆ r) : c ⊆ pivotRegion v r := by
  rintro ⟨w, s⟩ present
  by_cases eq : w = v
  · subst w
    cases s <;> simp [pivotRegion]
  · exact pivotRegion_contains v r (sub (Finset.mem_filter.mpr ⟨present, eq⟩))

private theorem side_mono {g f : Key} (sub : g ⊆ f) (v : Nat) (s : Bool) :
    side g v s ⊆ side f v s := by
  intro d hd
  obtain ⟨r, hr, pos, neg, same⟩ := mem_side.mp hd
  exact mem_side.mpr ⟨r, sub hr, pos, neg, same⟩

theorem project_mono {g f : Key} (sub : g ⊆ f) (v : Nat) : project g v ⊆ project f v := by
  intro d hd
  rcases Finset.mem_union.mp hd with free | resolved
  · obtain ⟨hr, no⟩ := Finset.mem_filter.mp free
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨sub hr, no⟩)
  · obtain ⟨⟨p, hp, q, hq, same⟩, taut⟩ := mem_resolvents.mp resolved
    exact Finset.mem_union_right _ (mem_resolvents.mpr
      ⟨⟨p, side_mono sub v true hp, q, side_mono sub v false hq, same⟩, taut⟩)

private theorem projected_local {g f : Key} {v : Nat} {r : Row}
    (localRows : ∀ q ∈ f, q ⊆ pivotRegion v r → q ∈ g)
    {d : Row} (output : d ∈ project f v) (sub : d ⊆ r) : d ∈ project g v := by
  rcases Finset.mem_union.mp output with free | resolved
  · obtain ⟨hr, no⟩ := Finset.mem_filter.mp free
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨localRows _ hr (sub.trans (pivotRegion_contains v r)), no⟩)
  · obtain ⟨⟨p, hp, q, hq, rfl⟩, taut⟩ := mem_resolvents.mp resolved
    have fromSide (s : Bool) {t : Row} (member : t ∈ side f v s) (small : t ⊆ r) :
        t ∈ side g v s := by
      obtain ⟨c, hc, pos, neg, rfl⟩ := mem_side.mp member
      exact mem_side.mpr ⟨c, localRows c hc (subset_pivotRegion small), pos, neg, rfl⟩
    exact Finset.mem_union_right _ (mem_resolvents.mpr
      ⟨⟨p, fromSide true hp (Finset.subset_union_left.trans sub),
        q, fromSide false hq (Finset.subset_union_right.trans sub), rfl⟩, taut⟩)

theorem elimination_row_persists {g f : Key} {v : Nat} {r : Row} (included : g ⊆ f)
    (row : r ∈ eliminate g v)
    (localRows : ∀ q ∈ f, q ⊆ pivotRegion v r → q ∈ g) : r ∈ eliminate f v := by
  obtain ⟨inProject, minimalRow⟩ := Finset.mem_filter.mp row
  apply Finset.mem_filter.mpr
  refine ⟨project_mono included v inProject, ?_⟩
  rintro ⟨d, hd, smaller⟩
  exact minimalRow ⟨d, projected_local localRows hd smaller.subset, smaller⟩

end CanonicalResidual

#print axioms CanonicalResidual.elimination_row_persists
