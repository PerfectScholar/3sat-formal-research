import ResidualHornSharedProductFactoredTransversalFixed
import ResidualHornSharedProductFactoredTransversalNative
import ResidualHornSharedProductFactoredNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SharedJoinHardness (Frames Joint encFrames)

set_option maxRecDepth 19000
set_option maxHeartbeats 3200000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev KG := encPair (encList encNat) AffineRows.encSystem

theorem reduction_to_fixed :
    ∃ build : CNF Nat → Frames, ComputableInPolyTime build C encFrames ∧
      ∀ f, Thin (build f).1 ∧ Fixed (build f) ∧ (Joint (build f) ↔ f ∈ ThreeSAT) := by
  obtain ⟨prepare,cost,exactInput⟩ := AffineEmptyThreeEncoding.threeSAT_promised_reduction
  refine ⟨encode ∘ prepare,encode_poly.comp cost,fun f => ⟨thin _,encode_fixed _,?_⟩⟩
  have input := exactInput f
  have width : ∀ c ∈ prepare f,c.length = 3 := by
    intro c hc
    obtain ⟨l,r,s,rfl,_⟩ := Clause.isExactThreeDistinct_iff.mp (input.1 c hc)
    rfl
  exact (encode_exact width).trans input.2.2

theorem P_eq_NP_of_fixed_solver (d : Frames → Bool)
    (time : ComputableInPolyTime d encFrames B)
    (correct : ∀ p, Thin p.1 → Fixed p → (d p = true ↔ Joint p))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  obtain ⟨build,cost,spec⟩ := reduction_to_fixed
  have polynomial : ThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨d ∘ build,time.comp cost,fun f => ?_⟩
    obtain ⟨small,fixed,on⟩ := spec f
    exact ((correct _ small fixed).trans on).symm
  exact ThreeSAT_npComplete.P_eq_NP_of_mem_P polynomial enc

theorem P_eq_NP_of_fixed_kernel_solver (d : Coordinates.Kernel → Bool)
    (time : ComputableInPolyTime d KG B)
    (correct : ∀ p, Thin p.1 → Fixed p →
      (d (Coordinates.makeKernel p) = true ↔ Coordinates.RealModel (Coordinates.makeKernel p)))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_fixed_solver (d ∘ Coordinates.makeKernel) (time.comp Coordinates.kernel_poly)
    (fun p small fixed => (correct p small fixed).trans (Coordinates.kernel_exact small)) enc

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal
