import ResidualOpenTerminalSummary
import ResidualOpenTerminalCNFLower

/-! Linear-size ternary inputs whose exact CNF boundary tables have exponential size. -/
namespace CanonicalResidual.OpenTerminalParity

open Cslib Cslib.Logic.PL Cslib.Complexity Finset BitString
open AffineExpanderChain (Name)
open AffineExpanderChain.SharedTerminal (terminal terminal_injective)

theorem expander_boundary_compression (m : Nat) (positive : 1 ≤ m) :
    ∃ f : CNF Nat, ∃ border : Fin (m+1) ↪ Nat, ∃ names : List Nat,
      f.length ≤ 488*(m+1) ∧ (∀ r ∈ f, r.length = 3) ∧ names.Nodup ∧
      (∀ v, v ∈ names ↔ ∃ i, border i = v) ∧
      (∀ a, (summary (f,names)).Holds a ↔ parityOn univ (a ∘ border) = false) ∧
      (∀ h : CNF (Fin (m+1)),
        (∀ bits, h.eval bits = true ↔ ∃ a, f.eval a = true ∧ ∀ i, a (border i) = bits i) → 2^m ≤ h.length) := by
  have : Nontrivial (Fin (m+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let g := RotationMap.expander (Fin (m+1))
  let e := Fintype.card g.edges
  let renumber : Fin e ≃ g.edges := (Fintype.equivFin g.edges).symm
  let ends := g.edgeEnds ∘ renumber
  let enc : Name (Fin (m+1)) (Fin e) ↪ Nat := ⟨Encodable.encode,Encodable.encode_injective⟩
  let ports : Finset (Fin (m+1)) := univ
  let closed : Fin (m+1) → Bool := fun _ => false
  let f := body enc ends ports closed
  let border : Fin (m+1) ↪ Nat := ⟨terminal enc ends,terminal_injective enc ends⟩
  let names := boundaryNames enc ends ports
  have lower : (1:ℝ)/6000 ≤ g.edgeExpansion := RotationMap.le_edgeExpansion_expander (Fin (m+1))
  have connected : (Multigraph.toSimpleGraph ends).Connected := by
    change (Multigraph.toSimpleGraph (g.edgeEnds ∘ renumber)).Connected
    rw [Multigraph.toSimpleGraph_comp,g.toSimpleGraph_edgeEnds]
    exact g.connected_toSimpleGraph_of_edgeExpansion_pos (lt_of_lt_of_le (by norm_num) lower)
  have deg (v : Fin (m+1)) : (Multigraph.incidence ends v).card ≤ 120 := by
    change (Multigraph.incidence (g.edgeEnds ∘ renumber) v).card ≤ 120
    rw [Multigraph.card_incidence_comp]
    simpa using g.card_incidence_edgeEnds_le v
  have size : f.length ≤ 488*(m+1) := by
    simpa only [Fintype.card_fin,Nat.reduceAdd,Nat.reduceMul] using body_length enc ends ports closed deg
  refine ⟨f,border,names,size,body_width enc ends ports closed,boundary_nodup enc ends ports,?_,?_,?_⟩
  · intro v
    simp [names,border,boundaryNames,ports]
  · intro a
    rw [summary_open_terminals enc ends ports closed connected,boundaryEquation_exact]
    simp [ports,border,parityOn]
  · let idx : Fin (m+1) ≃ ports :=
      ⟨fun i => ⟨i,mem_univ i⟩,Subtype.val,fun _ => rfl,fun _ => Subtype.ext rfl⟩
    intro h exact_
    exact projection_cnf_lower enc ends ports idx closed connected h exact_

end CanonicalResidual.OpenTerminalParity
