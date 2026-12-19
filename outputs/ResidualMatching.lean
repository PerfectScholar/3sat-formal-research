import CanonicalResidual

/-! A matching that covers every touched clause gives a repair that leaves
all untouched variables unchanged. -/
namespace CanonicalResidual

open Cslib.Logic.PL Finset

def touched (f : Key) (names : Finset Nat) : Key :=
  f.filter fun r => ∃ l ∈ r, l.1 ∈ names

theorem mem_touched {f : Key} {names : Finset Nat} {r : Row} :
    r ∈ touched f names ↔ r ∈ f ∧ ∃ l ∈ r, l.1 ∈ names :=
  Finset.mem_filter

def Matches (f : Key) (names : Finset Nat) (select : Row → Nat) : Prop :=
  Set.InjOn select (touched f names) ∧
  ∀ r ∈ touched f names, select r ∈ names ∧ ∃ s : Bool, (select r, s) ∈ r

theorem holds_remove_touched {f : Key} {names : Finset Nat} {select : Row → Nat}
    (certificate : Matches f names select) {a : Nat → Bool} (model : Holds a (f \ touched f names)) :
    ∃ b : Nat → Bool, (∀ v ∉ names, b v = a v) ∧ Holds b f := by
  classical
  let option (v : Nat) := ∃ r ∈ touched f names, select r = v
  let b (v : Nat) :=
    if hit : option v then decide ((v, true) ∈ Classical.choose hit)
    else a v
  have unchanged (v : Nat) (outside : v ∉ names) : b v = a v := by
    unfold b
    apply dite_eq_right
    rintro ⟨r, present, rfl⟩
    exact outside (certificate.2 r present).1
  refine ⟨b, unchanged, ?_⟩
  intro r hr
  by_cases seen : r ∈ touched f names
  · let v := select r
    have hit : option v := ⟨r, seen, rfl⟩
    have found := Classical.choose_spec hit
    have same : Classical.choose hit = r := certificate.1 found.1 seen found.2
    refine ⟨(v, b v), ?_, rfl⟩
    dsimp only [b]
    rw [dite_eq_left hit, same]
    by_cases positive : (v, true) ∈ r
    · simp [positive]
    · obtain ⟨sign, present⟩ := (certificate.2 r seen).2
      cases sign
      · simpa [positive] using present
      · exact (positive present).elim
  · obtain ⟨l, hl, yes⟩ := model r (Finset.mem_sdiff.mpr ⟨hr, seen⟩)
    have outside : l.1 ∉ names := fun inside => seen (mem_touched.mpr ⟨hr, l, hl, inside⟩)
    exact ⟨l, hl, (unchanged _ outside).trans yes⟩

theorem matching_remove_sat {f : Key} {names : Finset Nat} {select : Row → Nat}
    (certificate : Matches f names select) : Sat (f \ touched f names) ↔ Sat f := by
  constructor
  · rintro ⟨a, model⟩
    obtain ⟨b, _, yes⟩ := holds_remove_touched certificate model
    exact ⟨b, yes⟩
  · rintro ⟨a, model⟩
    exact ⟨a, fun r hr => model r (Finset.mem_sdiff.mp hr).1⟩

theorem matching_card_le {f : Key} {names : Finset Nat} {select : Row → Nat}
    (certificate : Matches f names select) : (touched f names).card ≤ names.card := by
  rw [← Finset.card_image_of_injOn certificate.1]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr (fun r hr => (certificate.2 r hr).1))

theorem matches_of_subset {f g : Key} {names : Finset Nat} {select : Row → Nat}
    (sub : f ⊆ g) (certificate : Matches g names select) : Matches f names select := by
  have included : touched f names ⊆ touched g names := by
    intro r present
    obtain ⟨old, reached⟩ := mem_touched.mp present
    exact mem_touched.mpr ⟨sub old, reached⟩
  exact ⟨fun _ hr _ hq same => certificate.1 (included hr) (included hq) same,
    fun r hr => certificate.2 r (included hr)⟩

end CanonicalResidual

#print axioms CanonicalResidual.holds_remove_touched
#print axioms CanonicalResidual.matching_remove_sat
