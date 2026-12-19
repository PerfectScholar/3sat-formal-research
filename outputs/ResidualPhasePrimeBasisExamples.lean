import ResidualPhasePrimeBasisPivot
import ResidualPhasePrimeBasisAuxiliary

namespace CanonicalResidual.ProjectionWidth.PrimeBasis

open Cslib.Logic.PL
open WideAuxiliary (ExtendsBy)

private def absorbed : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(3,true),(4,true)],
    [(0,false),(3,true),(4,true)],[(0,false),(1,true),(5,true)]]

theorem absorbs_before_emitting :
    (BoundedPivot.summary (absorbed,0)).length = 4 ∧
    (BoundedPivot.summary (absorbed,0)).any (fun r => decide (3 < r.length)) = true ∧
    hasWide (sides (absorbed,0)) = false ∧
    (tryPivot (absorbed,0)).map List.length = some 2 ∧
    pack (render (sides (absorbed,0))) = pack [[(3,true),(4,true)],[(1,true),(2,true),(5,true)]] := by
  decide +kernel

private def overlap : Unate.Phases :=
  ([[(1,true),(2,true)],[(3,true),(4,true)]],[[(1,true),(2,true)],[(5,true),(6,true)]])

private def relation : Key := crossing (pack overlap.1) (pack overlap.2)

theorem shared_edge_can_leave_wide_prime :
    alignedCheck overlap = true ∧ hasWide overlap = true ∧ synthesize overlap = none ∧
    (allLiterals relation).card = 6 ∧ (wideLiterals relation).card = 4 := by
  decide +kernel

theorem overlap_aux_minimum {g : CNF Nat} {aux : Finset Nat} (exactRep : Extensional g aux relation)
    (width : ∀ r ∈ g, r.length ≤ 3) : 3 ≤ g.length := by
  obtain ⟨sign,first,second⟩ := alignment shared_edge_can_leave_wide_prime.1
  have lower := mixed_literal_capacity (crossing_aligned first second) exactRep width
  change 2 * (allLiterals relation).card + (wideLiterals relation).card ≤ 6 * g.length at lower
  rw [shared_edge_can_leave_wide_prime.2.2.2.1,shared_edge_can_leave_wide_prime.2.2.2.2] at lower
  omega

private def compact : CNF Nat := [[(1,true),(2,true)],[(7,true),(3,true),(4,true)],[(7,false),(5,true),(6,true)]]

theorem overlap_attains_minimum : Extensional compact {7} relation ∧ compact.length = 3 ∧
    ∀ r ∈ compact, r.length ≤ 3 := by
  refine ⟨?_,rfl,?_⟩
  · intro a
    have key : pack (BoundedPivot.output (compact,7)) = minimal relation := by decide +kernel
    have projection : (∃ b : Bool, compact.eval (Function.update a 7 b) = true) ↔ Holds a relation := by
      rw [← BoundedPivot.output_exact (compact,7) a,← pack_holds,key,holds_minimal]
    rw [← projection]
    constructor
    · rintro ⟨b,agree,model⟩
      have same : b = Function.update a 7 (b 7) := by
        funext v
        by_cases hit : v = 7
        · subst v
          simp
        · rw [Function.update_of_ne hit]
          exact agree v (by simpa only [Finset.mem_singleton] using hit)
      exact ⟨b 7,same ▸ model⟩
    · rintro ⟨bit,model⟩
      exact ⟨_,fun v off => Function.update_of_ne (by simpa only [Finset.mem_singleton] using off) ..,model⟩
  · intro r hr
    have yes : compact.all WidthThreeProjection.short = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp yes r hr)

end CanonicalResidual.ProjectionWidth.PrimeBasis

#print axioms CanonicalResidual.ProjectionWidth.PrimeBasis.absorbs_before_emitting
#print axioms CanonicalResidual.ProjectionWidth.PrimeBasis.overlap_aux_minimum
#print axioms CanonicalResidual.ProjectionWidth.PrimeBasis.overlap_attains_minimum
