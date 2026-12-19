import ResidualResolution

/-! A wide clause can require its full width in any exact clause summary. -/
namespace CanonicalResidual

open Cslib.Logic.PL Finset

theorem clause_summary_width (wide : Row) (notTaut : ¬ Tautological wide) (summary : Key)
    (exactSummary : ∀ a : Nat → Bool, Holds a summary ↔ ∃ l ∈ wide, a l.1 = l.2) :
    ∃ r ∈ summary, wide ⊆ r := by
  classical
  let reject := fun v : Nat => decide ((v, false) ∈ wide)
  have misses (l : Literal Nat) (inside : l ∈ wide) : reject l.1 ≠ l.2 := by
    rcases l with ⟨v, s⟩
    cases s
    · simp [reject, inside]
    · have absent : (v,false) ∉ wide := fun h => notTaut ⟨(v,true), inside, h⟩
      simp [reject, absent]
  have noModel : ¬ Holds reject summary := fun h => by
    obtain ⟨l, hl, val⟩ := (exactSummary reject).mp h
    exact misses l hl val
  have rejected : ∃ r : Row, ∃ _ : r ∈ summary, ¬ ∃ l ∈ r, reject l.1 = l.2 := by
    simpa only [Holds, not_forall, not_imp] using noModel
  obtain ⟨r, hr, missing⟩ := rejected
  refine ⟨r, hr, ?_⟩
  intro l hl
  let now := LocalWitnessRepair.overwrite reject l.1 l.2
  have accepts : Holds now summary :=
    (exactSummary now).mpr ⟨l, hl, by simp [now, LocalWitnessRepair.overwrite]⟩
  obtain ⟨q, hq, changed⟩ := accepts r hr
  have name : q.1 = l.1 := by
    by_contra diff
    exact missing ⟨q, hq, by simpa [now, LocalWitnessRepair.overwrite, diff] using changed⟩
  have value : l.2 = q.2 := by simpa [now, LocalWitnessRepair.overwrite, name] using changed
  exact (Prod.ext name value.symm : q = l) ▸ hq

def widthExample : Key :=
  {{(0,true), (1,true), (2,true)}, {(0,false), (3,true), (4,true)}}

def wideExampleRow : Row := {(1,true), (2,true), (3,true), (4,true)}

private theorem eliminate_widthExample : eliminate widthExample 0 = {wideExampleRow} := by decide

theorem widthExample_exact_projection (summary : Key)
    (exactProjection : ∀ a : Nat → Bool, Holds a summary ↔
      ∃ b : Bool, Holds (LocalWitnessRepair.overwrite a 0 b) widthExample) :
    ∃ r ∈ summary, 4 ≤ r.card := by
  have wide : ∀ a : Nat → Bool, Holds a summary ↔ ∃ l ∈ wideExampleRow, a l.1 = l.2 := by
    intro a
    rw [exactProjection, ← holds_eliminate, eliminate_widthExample]
    constructor
    · intro h
      exact h _ (Finset.mem_singleton_self _)
    · intro h r hr
      obtain rfl := Finset.mem_singleton.mp hr
      exact h
  obtain ⟨r, hr, covers⟩ := clause_summary_width wideExampleRow (by decide) summary wide
  have count : wideExampleRow.card = 4 := by decide
  exact ⟨r, hr, count ▸ Finset.card_le_card covers⟩

end CanonicalResidual

#print axioms CanonicalResidual.clause_summary_width
#print axioms CanonicalResidual.widthExample_exact_projection
