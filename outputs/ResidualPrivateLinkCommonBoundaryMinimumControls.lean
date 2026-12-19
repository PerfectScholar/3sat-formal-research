import ResidualPrivateLinkCommonBoundarySignedMinimum

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.Minimum.Controls

open Cslib.Logic.PL
open CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.Controls (wideFamily)
open WideAuxiliary (ExtendsBy)

private def overlap (same : Bool) : CNF Nat :=
  [[(0,true),(1,true),(2,true),(3,true)],[(0,true),(1,true),(2,same),(3,true)]]

theorem overlap_same_incidence :
    (overlap true).map (List.map Prod.fst) = (overlap false).map (List.map Prod.fst) := rfl

private theorem duplicate_relation (a : Nat → Bool) :
    (overlap true).eval a = (wideFamily 1).eval a := by
  change CNF.eval a [[(0,true),(1,true),(2,true),(3,true)],
    [(0,true),(1,true),(2,true),(3,true)]] =
      CNF.eval a [[(0,true),(1,true),(2,true),(3,true)]]
  simp [CNF.eval_cons,CNF.eval_nil]

theorem duplicate_minimum :
    (∃ f : CNF Nat, ∃ aux : Finset Nat, Represents f aux (overlap true) ∧
      (∀ r ∈ f, r.length ≤ 3) ∧ f.length = 2) ∧
    ∀ (f : CNF Nat) (aux : Finset Nat), Represents f aux (overlap true) →
      (∀ r ∈ f, r.length ≤ 3) → 2 ≤ f.length := by
  refine ⟨⟨witness 1,{4},fun a => ?_,(witness_size 1).2,(witness_size 1).1⟩,?_⟩
  · rw [duplicate_relation]
    exact witness_exact 1 a
  · intro f aux exact width
    apply clause_lower (by decide : 0 < 1) width
    intro a
    rw [← duplicate_relation]
    exact exact a

def short : CNF Nat := [[(0,true),(1,true),(3,true)]]

private theorem opposite_relation (a : Nat → Bool) :
    short.eval a = (overlap false).eval a := by
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
    simp [short,overlap,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h0,h1,h2,h3]

theorem opposite_minimum :
    Represents short ∅ (overlap false) ∧ short.length = 1 ∧
      ∀ r ∈ short, r.length ≤ 3 := by
  refine ⟨fun a => ?_,rfl,?_⟩
  · rw [← opposite_relation]
    constructor
    · rintro ⟨b,keep,on⟩
      have same : b = a := funext (fun v => keep v (Finset.notMem_empty v))
      exact same ▸ on
    · intro on
      exact ⟨a,fun _ _ => rfl,on⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact (le_rfl : 3 ≤ 3)

theorem opposite_needs_one {f : CNF Nat} {aux : Finset Nat}
    (exact : Represents f aux (overlap false)) : 1 ≤ f.length := by
  apply List.length_pos_iff.mpr
  intro empty
  subst f
  have bad := (exact (fun _ => false)).mp ⟨fun _ => false,fun _ _ => rfl,rfl⟩
  rw [← opposite_relation] at bad
  simp [short,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] at bad

#print axioms overlap_same_incidence
#print axioms duplicate_minimum
#print axioms opposite_minimum
#print axioms opposite_needs_one

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.Minimum.Controls
