import ResidualRegionalPhases

/-! A region's residual depends only on the boundary names occurring in that region. -/
namespace CanonicalResidual.BatchSeparators

theorem residual_eq_of_agrees_on_support (f : Key) (boundary first second : Finset Nat)
    (agree : ∀ v ∈ vars f ∩ boundary, v ∈ first ↔ v ∈ second) :
    residual f boundary first = residual f boundary second := by
  have samePart {row : Row} (present : row ∈ f) :
      Disjoint row (plan boundary first) ↔ Disjoint row (plan boundary second) := by
    have sameLiteral (l : Nat × Bool) (used : l ∈ row) :
        l ∈ plan boundary first ↔ l ∈ plan boundary second := by
      simp only [mem_plan_iff]
      apply and_congr_right
      intro on
      have active := mem_vars.mpr (show ∃ c ∈ f, ∃ b : Bool, (l.1,b) ∈ c from ⟨row,present,l.2,used⟩)
      have iffBits := agree l.1 (Finset.mem_inter.mpr ⟨active,on⟩)
      by_cases value : l.1 ∈ first
      · simp [value,iffBits.mp value]
      · have off : l.1 ∉ second := fun present => value (iffBits.mpr present)
        simp [value,off]
    constructor <;> intro disjoint <;> apply Finset.disjoint_left.mpr <;> intro l used assigned
    · exact Finset.disjoint_left.mp disjoint used ((sameLiteral l used).mpr assigned)
    · exact Finset.disjoint_left.mp disjoint used ((sameLiteral l used).mp assigned)
  ext r
  simp only [residual,Phase.mem_restrictPlan,names_plan]
  constructor
  · rintro ⟨row,present,disjoint,eq⟩
    exact ⟨row,present,(samePart present).mp disjoint,eq⟩
  · rintro ⟨row,present,disjoint,eq⟩
    exact ⟨row,present,(samePart present).mpr disjoint,eq⟩

def regionalBoundary (f : Key) (boundary side : Finset Nat) : Finset Nat :=
  vars (Components.part f side) ∩ boundary

theorem regionalResidual_image_eq (f : Key) (boundary side : Finset Nat) :
    boundary.powerset.image (fun bits => regionalResidual f boundary bits side) =
      (regionalBoundary f boundary side).powerset.image (fun bits => regionalResidual f boundary bits side) := by
  ext key
  constructor
  · intro present
    obtain ⟨bits,_,rfl⟩ := Finset.mem_image.mp present
    let localBits := bits ∩ regionalBoundary f boundary side
    refine Finset.mem_image.mpr ⟨localBits,Finset.mem_powerset.mpr Finset.inter_subset_right,?_⟩
    apply residual_eq_of_agrees_on_support
    intro v used
    simp [localBits,show v ∈ regionalBoundary f boundary side from used]
  · intro present
    obtain ⟨bits,allowed,rfl⟩ := Finset.mem_image.mp present
    refine Finset.mem_image.mpr ⟨bits,Finset.mem_powerset.mpr ?_,rfl⟩
    exact (Finset.mem_powerset.mp allowed).trans Finset.inter_subset_right

theorem regionalResidual_count (f : Key) (boundary side : Finset Nat) :
    ((legalBoundaryPhases f boundary).image (fun bits => regionalResidual f boundary bits side)).card ≤
      2^(regionalBoundary f boundary side).card := by
  have within : legalBoundaryPhases f boundary ⊆ boundary.powerset :=
    fun _ present => (mem_legalBoundaryPhases.mp present).1
  calc
    _ ≤ (boundary.powerset.image (fun bits => regionalResidual f boundary bits side)).card :=
      Finset.card_le_card (Finset.image_mono (fun bits => regionalResidual f boundary bits side) within)
    _ ≤ _ := by
      rw [regionalResidual_image_eq,← Finset.card_powerset]
      exact Finset.card_image_le

end CanonicalResidual.BatchSeparators

#print axioms CanonicalResidual.BatchSeparators.regionalResidual_image_eq
#print axioms CanonicalResidual.BatchSeparators.regionalResidual_count
