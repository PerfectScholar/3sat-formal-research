
import ResidualPrivateWireContractionNative
import ResidualChainPrivateOrientationWires

namespace CanonicalResidual.PrivateWireContraction.Image

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChainMatching.Resource.PrivateTickets (reduce reduce_poly source source_width)
open ChainMatching.Resource.PrivateTickets.MixedOrientation (normalized normalized_poly normalized_reduce_exact)
open ChainMatching.Resource.PrivateTickets.MixedOrientation.Image (hard_image_width_trace)

def projectedHard (f : CNF Nat) : CNF Nat := prepare (normalized (reduce f))

def HardResidual (f : CNF Nat) : Prop := ∃ input, f = projectedHard input

attribute [local irreducible] ComputableInPolyTime normalized reduce

theorem projectedHard_poly : ComputableInPolyTime projectedHard encCNF encCNF :=
  prepare_poly.comp (normalized_poly.comp reduce_poly)

theorem projectedHard_exact (f : CNF Nat) : (projectedHard f).Satisfiable ↔ f ∈ ThreeSAT :=
  (prepare_sat _).trans (normalized_reduce_exact f)

theorem hard_residual_shape {f : CNF Nat} (fromImage : HardResidual f) :
    (∀ r ∈ f, (r : Clause Nat).length ≤ 3) ∧ ∀ q, valid f q = false := by
  obtain ⟨input,rfl⟩ := fromImage
  refine ⟨prepare_width ?_,prepare_no_valid _⟩
  intro r hr
  have lengthIn : r.length ∈ (normalized (reduce input)).map List.length :=
    List.mem_map_of_mem hr
  rw [hard_image_width_trace] at lengthIn
  obtain ⟨old,used,size⟩ := List.mem_map.mp lengthIn
  exact size ▸ source_width input old used

theorem projected_image_hard : NPHard encCNF {f : CNF Nat | HardResidual f ∧ f.Satisfiable} := by
  apply ThreeSAT_npHard.trans
  refine ⟨projectedHard,projectedHard_poly,fun f => ?_⟩
  exact (projectedHard_exact f).symm.trans
    ⟨fun model => ⟨⟨f,rfl⟩,model⟩,And.right⟩

theorem P_eq_NP_after_blind_projection (decideCore : CNF Nat → Bool)
    (time : ComputableInPolyTime decideCore encCNF encBool)
    (correct : ∀ f, HardResidual f → (decideCore f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨decideCore ∘ projectedHard,time.comp projectedHard_poly,fun f => ?_⟩
  exact ((correct _ ⟨f,rfl⟩).trans (projectedHard_exact f)).symm

#print axioms projectedHard_poly
#print axioms hard_residual_shape
#print axioms projected_image_hard
#print axioms P_eq_NP_after_blind_projection

end CanonicalResidual.PrivateWireContraction.Image
