import ResidualColourNeighbourhoodBoundaryNAEFiveBoundaryAuxLower

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary

open Cslib.Logic.PL

set_option maxRecDepth 20000
set_option maxHeartbeats 3400000

/-- The auxiliary lower bound is unchanged by renaming the terminals and the private label. -/
theorem one_aux_impossible_labels {n : Nat} {V : Type} (large : 5 ≤ n)
    (labels : OneName n ↪ V) {bad : Ports n}
    {eqs : AffineSystem V} {raw : CNF V} (small : ∀ r ∈ raw, r.length ≤ 3)
    (affineScope : ∀ e ∈ eqs, ∀ x ∈ e.vars, x ∈ Set.range labels)
    (rawScope : ∀ x ∈ raw.vars, x ∈ Set.range labels) :
    ¬ (∀ p : Ports n,
      (∃ a : V → Bool, (∀ i, a (labels (some i)) = p i) ∧ eqs.Holds a ∧ raw.evalNAE a = true) ↔
      nonconstant (p+bad)) := by
  classical
  let pull : V → OneName n := Function.invFun labels
  have inverse (x : OneName n) : pull (labels x) = x := Function.leftInverse_invFun labels.injective x
  have recover {x : V} (live : x ∈ Set.range labels) : labels (pull x) = x := by
    obtain ⟨i,rfl⟩ := live
    rw [inverse]
  let pullEq : AffineEquation V → AffineEquation (OneName n) := fun e => ⟨e.vars.map pull,e.rhs⟩
  let abstractEqs : AffineSystem (OneName n) := eqs.map pullEq
  let abstractRaw := raw.relabel pull
  have abstractSmall : ∀ r ∈ abstractRaw, r.length ≤ 3 := by
    intro r used
    obtain ⟨row,listed,rfl⟩ := List.mem_map.mp used
    simpa using small row listed
  have equations (a : V → Bool) : abstractEqs.Holds (a ∘ labels) ↔ eqs.Holds a := by
    simp only [abstractEqs,AffineSystem.Holds,List.forall_mem_map]
    apply forall_congr'
    intro e
    apply imp_congr_right
    intro used
    have same : (e.vars.map ((a ∘ labels) ∘ pull)) = e.vars.map a := by
      apply List.map_congr_left
      intro x listed
      exact congrArg a (recover (affineScope e used x listed))
    simp only [pullEq,AffineEquation.Holds,List.map_map,same]
  have clauses (a : V → Bool) : abstractRaw.evalNAE (a ∘ labels) = raw.evalNAE a := by
    simp only [abstractRaw,CNF.evalNAE_relabel]
    exact CNF.evalNAE_congr (fun x used => congrArg a (recover (rawScope x used)))
  intro claims
  apply one_aux_impossible (eqs := abstractEqs) large abstractSmall (bad := bad)
  intro p
  rw [← claims p]
  constructor
  · rintro ⟨bit,eqModel,rawModel⟩
    let a : V → Bool := one p bit ∘ pull
    have same : a ∘ labels = one p bit := by
      funext i
      simp [a,inverse]
    refine ⟨a,fun i => congrFun same (some i),?_,?_⟩
    · exact (equations a).mp (same.symm ▸ eqModel)
    · rw [← clauses a,same]; exact rawModel
  · rintro ⟨a,h,eqModel,rawModel⟩
    let bit := a (labels none)
    have same : a ∘ labels = one p bit := by
      funext i
      cases i with
      | none => rfl
      | some i => exact h i
    exact ⟨bit,same ▸ (equations a).mpr eqModel,same ▸ (clauses a).trans rawModel⟩

#print axioms one_aux_impossible_labels

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary
