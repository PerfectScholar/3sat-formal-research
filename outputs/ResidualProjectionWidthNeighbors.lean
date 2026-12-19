import ResidualResolution

/-! A rejected assignment with many accepting one-bit neighbors forces a wide clause. -/
namespace CanonicalResidual

open Cslib.Logic.PL

theorem row_of_accepting_neighbors (summary : Key) (a : Nat → Bool) (names : Finset Nat)
    (rejected : ¬ Holds a summary)
    (neighbors : ∀ v ∈ names, Holds (LocalWitnessRepair.overwrite a v (!(a v))) summary) :
    ∃ r ∈ summary, names.image (fun v => (v,!(a v))) ⊆ r := by
  classical
  have bad : ∃ r : Row, ∃ _ : r ∈ summary, ¬ ∃ l ∈ r, a l.1 = l.2 := by
    simpa only [Holds,not_forall,not_imp] using rejected
  obtain ⟨r,hr,misses⟩ := bad
  refine ⟨r,hr,?_⟩
  intro l used
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp used
  obtain ⟨m,hm,hit⟩ := neighbors v hv r hr
  have atChanged : m.1 = v := by
    by_contra different
    exact misses ⟨m,hm,by simpa [LocalWitnessRepair.overwrite,different] using hit⟩
  have sign : m.2 = !(a v) := by
    simpa [LocalWitnessRepair.overwrite,atChanged] using hit.symm
  exact (Prod.ext atChanged sign : m = (v,!(a v))) ▸ hm

theorem width_of_accepting_neighbors (summary : Key) (a : Nat → Bool) (names : Finset Nat)
    (rejected : ¬ Holds a summary)
    (neighbors : ∀ v ∈ names, Holds (LocalWitnessRepair.overwrite a v (!(a v))) summary) :
    ∃ r ∈ summary, names.card ≤ r.card := by
  obtain ⟨r,hr,sub⟩ := row_of_accepting_neighbors summary a names rejected neighbors
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun _ _ same => congrArg Prod.fst same)] at count
  exact ⟨r,hr,count⟩

end CanonicalResidual

#print axioms CanonicalResidual.width_of_accepting_neighbors
