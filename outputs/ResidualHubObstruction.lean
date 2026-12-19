import BalancedGridBarrier
import ResidualSeparator

/-! Two shared anchor variables keep the primal graph connected through
any single-name cut. Added rows cross grid intervals, preserving the
certificates against width-three elimination and matching repair. -/
namespace CanonicalResidual.Separator

open Cslib.Logic.PL Finset GridBarrier

def offsetRoot : Nat ↪ Nat := ⟨fun v => v + 2, fun _ _ h => Nat.add_right_cancel h⟩

def seedRow : Row := {(0,true), (1,true), (2,true)}

def seed (f : Key) : Key := rename offsetRoot f ∪ {seedRow}

def base (f : Key) : Key := paddedOf balancedShape (seed f)

def link (v : Nat) : Row := {(0,true), (9,true), (v,true)}

def links (f : Key) : Key := (vars f).image link

def anchored (f : Key) : Key := base f ∪ links (base f)

theorem vars_mono {f g : Key} (included : f ⊆ g) : vars f ⊆ vars g := by
  rintro v hv
  obtain ⟨row, present, phase, lit⟩ := mem_vars.mp hv
  exact mem_vars.mpr ⟨row, included present, phase, lit⟩

private theorem present_root (f : Key) {r : Nat} (small : r < 2) : r ∈ vars (seed f) := by
  have old : seedRow ∈ seed f := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have rangeCase : r = 0 ∨ r = 1 := by omega
  rcases rangeCase with rfl | rfl
  · exact mem_vars.mpr ⟨seedRow, old, true, by decide⟩
  · exact mem_vars.mpr ⟨seedRow, old, true, by decide⟩

private theorem cell_used : ∀ i : Fin 9, i.val ∈ vars balancedRows := by decide

private theorem present_cell (f : Key) {r : Nat} (small : r < 2) (i : Fin 9) :
    shift r i.val ∈ vars (base f) := by
  obtain ⟨row, present, phase, lit⟩ := mem_vars.mp (cell_used i)
  let moved := row.map (litMap (shift r))
  have inside : moved ∈ gridOf balancedShape r := mem_rename.mpr ⟨row,present,rfl⟩
  exact mem_vars.mpr ⟨moved, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨r,present_root f small,inside⟩), phase, (mem_mapped_lit (shift r) i.val phase).mpr lit⟩

theorem range_in_base (f : Key) : Finset.range 18 ⊆ vars (base f) := by
  intro v hv
  have v18 := Finset.mem_range.mp hv
  by_cases first : v < 9
  · have eq : shift 0 v = v := by change 9*0+v = v; omega
    exact eq ▸ present_cell f (r := 0) (by decide) ⟨v,first⟩
  · let i : Fin 9 := ⟨v-9, by omega⟩
    have eq : shift 1 i.val = v := by change 9*1+(v-9) = v; omega
    exact eq ▸ present_cell f (r := 1) (by decide) i

private theorem lower_in_base (f : Key) {v : Nat} (small : v < 18) : v ∈ vars (base f) :=
  range_in_base f (Finset.mem_range.mpr small)

private theorem links_vars_subset (f : Key) (h0 : 0 ∈ vars f) (h9 : 9 ∈ vars f) :
    vars (links f) ⊆ vars f := by
  intro v hv
  obtain ⟨row, present, s, lit⟩ := mem_vars.mp hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp present
  simp only [link, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at lit
  rcases lit with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact h0
  · exact h9
  · exact hw

theorem anchored_vars (f : Key) : vars (anchored f) = vars (base f) := by
  apply Finset.Subset.antisymm _ (vars_mono Finset.subset_union_left)
  intro v hv
  obtain ⟨r, hr, phase, lit⟩ := mem_vars.mp hv
  rcases Finset.mem_union.mp hr with original | guard
  · exact mem_vars.mpr ⟨r,original,phase,lit⟩
  · exact links_vars_subset _ (lower_in_base f (by decide)) (lower_in_base f (by decide))
      (mem_vars.mpr ⟨r,guard,phase,lit⟩)

theorem anchored_sat (f : Key) : Sat (anchored f) ↔ Sat f := by
  constructor
  · rintro ⟨b, model⟩
    have source := paddedOf_project balancedShape (f := seed f)
      (fun row present => model row (Finset.mem_union_left _ present))
    exact ⟨(b ∘ scale) ∘ offsetRoot, (holds_rename offsetRoot f _).mp
      (fun row present => source row (Finset.mem_union_left _ present))⟩
  · rintro ⟨a, model⟩
    let value (v : Nat) := if v < 2 then true else a (v-2)
    have recovers : value ∘ offsetRoot = a := by
      funext v
      change (if v+2 < 2 then true else a (v+2-2)) = a v
      simp
    have withSeed : Holds value (seed f) := by
      intro row present
      rcases Finset.mem_union.mp present with source | guard
      · exact (holds_rename offsetRoot f value).mpr (recovers.symm ▸ model) row source
      · obtain rfl := Finset.mem_singleton.mp guard
        exact ⟨(0,true), by decide, by rfl⟩
    have left : Holds (extended value) (base f) := paddedOf_lift balancedShape withSeed
    have anchorZero : extended value 0 = true := extended_scale value 0
    refine ⟨extended value, ?_⟩
    intro row present
    rcases Finset.mem_union.mp present with original | guard
    · exact left row original
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp guard
      exact ⟨(0,true), Finset.mem_insert_self _ _, anchorZero⟩

private theorem seed_width (f : Key) (width : ∀ r ∈ f, r.card = 3) :
    ∀ r ∈ seed f, r.card = 3 := by
  intro r present
  rcases Finset.mem_union.mp present with source | marker
  · obtain ⟨old, ho, rfl⟩ := mem_rename.mp source
    simpa only [Finset.card_map] using width old ho
  · obtain rfl := Finset.mem_singleton.mp marker
    decide

private theorem links_cross (f : Key) : ∀ row ∈ links f, ∀ root : Nat,
    ¬ ∀ l ∈ row, 9*root ≤ l.1 ∧ l.1 < 9*root+9 := by
  intro row present root confines
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp present
  have first := (confines (0,true) (by simp [link])).1
  have second := (confines (9,true) (by simp [link])).2
  change 9*root ≤ 0 at first
  change 9 < 9*root+9 at second
  omega

theorem anchored_elimination_fixed (f : Key) (width : ∀ r ∈ f, r.card = 3) :
    pickEliminate (anchored f) = none := by
  apply pickEliminate_none
  intro v present admissible
  have baseName : v ∈ vars (base f) := anchored_vars f ▸ present
  have wide := paddedOf_blocked_with balancedShape (seed f) (links (base f))
    (by
      intro r hr w sub
      have small := Finset.card_le_card sub
      have size := seed_width f width r hr
      simp at small
      omega)
    (links_cross _)
  obtain ⟨row, narrow, large⟩ := wide v baseName
  have bound := admissible.2 row narrow
  omega

theorem anchored_no_matching (f : Key) (names : Finset Nat)
    (sub : names ⊆ vars (anchored f)) (nonempty : names.Nonempty) :
    ¬ ∃ select, Matches (anchored f) names select := by
  rintro ⟨select, good⟩
  exact balanced_grid_no_matching (seed f) names (anchored_vars f ▸ sub) nonempty
    ⟨select, matches_of_subset Finset.subset_union_left good⟩

private theorem one_survives {fence : Finset Nat} (cap : fence.card ≤ 1) {v w : Nat} (ne : v ≠ w) :
    v ∉ fence ∨ w ∉ fence := by
  by_cases hv : v ∈ fence
  · right
    intro hw
    have two : ({v,w} : Finset Nat) ⊆ fence := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | same
      · exact hv
      · exact (Finset.mem_singleton.mp same).symm ▸ hw
    have count := Finset.card_le_card two
    simp [ne] at count
    omega
  · exact Or.inl hv

private theorem link_in_anchored (f : Key) {v : Nat} (present : v ∈ vars (anchored f)) :
    link v ∈ anchored f :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, anchored_vars f ▸ present, rfl⟩)

private theorem is_core_anchor {v : Nat} (h : v = 0 ∨ v = 9) (w : Nat) :
    (v,true) ∈ link w := by rcases h with rfl | rfl <;> simp [link]

theorem anchored_no_small_cut (f : Key) {inside fence : Finset Nat}
    (cap : fence.card ≤ 1) (sub : inside ⊆ vars (anchored f)) (nonempty : inside.Nonempty)
    (boundary : IsBoundary (anchored f) fence inside) :
    vars (anchored f) \ fence ⊆ inside := by
  obtain ⟨x, hx⟩ := nonempty
  have hub : ∃ h : Nat, (h = 0 ∨ h = 9) ∧ h ∉ fence := by
    rcases one_survives cap (by decide : (0 : Nat) ≠ 9) with left | right
    · exact ⟨0, Or.inl rfl, left⟩
    · exact ⟨9, Or.inr rfl, right⟩
  obtain ⟨h, belongs, safe⟩ := hub
  have entry : h ∈ inside := by
    exact extend_inside boundary (p := (x,true)) (link_in_anchored f (sub hx))
      (by simp [link]) (is_core_anchor belongs x) hx safe
  intro v hv
  obtain ⟨used, away⟩ := Finset.mem_sdiff.mp hv
  exact extend_inside boundary (q := (v,true)) (link_in_anchored f used)
    (is_core_anchor belongs v) (by simp [link]) entry away

theorem anchored_cutCheck_false (f : Key) (cap : Nat) (small : cap < 17)
    {inside fence : Finset Nat} (one : fence.card ≤ 1) :
    cutCheck cap (anchored f) fence inside = false := by
  cases check : cutCheck cap (anchored f) fence inside
  · rfl
  · obtain ⟨nonempty, sub, _, limit, boundary, _⟩ := cutCheck_iff.mp check
    have rest := anchored_no_small_cut f one sub nonempty boundary
    have all : Finset.range 18 ⊆ inside ∪ fence := by
      intro v hv
      by_cases omitted : v ∈ fence
      · exact Finset.mem_union_right _ omitted
      · exact Finset.mem_union_left _ (rest (Finset.mem_sdiff.mpr
          ⟨(anchored_vars f).symm ▸ range_in_base f hv, omitted⟩))
    have cover := (Finset.card_le_card all).trans (Finset.card_union_le inside fence)
    simp only [Finset.card_range] at cover
    omega

theorem balanced_local_cut : cutCheck 8 balancedRows {0} {1,2,3,4,5,6,7,8} = true := by decide

end CanonicalResidual.Separator

#print axioms CanonicalResidual.Separator.anchored_sat
#print axioms CanonicalResidual.Separator.anchored_elimination_fixed
#print axioms CanonicalResidual.Separator.anchored_no_matching
#print axioms CanonicalResidual.Separator.anchored_cutCheck_false
#print axioms CanonicalResidual.Separator.balanced_local_cut
