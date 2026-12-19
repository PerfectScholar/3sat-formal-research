import ResidualGuardedParityDelayedSyndromeRigidity

/-! Pull back the shared equations and semantic periods of a rewritten signature image. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage

open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open Cslib.Logic.PL

theorem coordinates_shift (G : Equations) (fs : Body) (a b : Assignment) :
    coordinatesOf G fs (Quotient.shift a b) =
      Quotient.shift (coordinatesOf G fs a) (coordinatesOf G fs b) := by
  funext v
  simp only [Quotient.shift, coordinatesOf]
  split
  · exact Periods.linear_add _ _ _
  · rfl

theorem coordinates_zero (G : Equations) (fs : Body) :
    coordinatesOf G fs (fun _ => 0) = fun _ => 0 := by
  funext v
  simp only [coordinatesOf]
  split
  · simp [value]
  · rfl

private theorem shiftSum_congr_length {fs gs : Body} (same : fs.length = gs.length)
    (j : Nat) (s : Periods.Signatures) : Periods.shiftSum fs 0 j s = Periods.shiftSum gs 0 j s := by
  change (fs.zipIdx.map ((fun k => s k j) ∘ Prod.snd)).sum =
    (gs.zipIdx.map ((fun k => s k j) ∘ Prod.snd)).sum
  simp only [← List.map_map, List.zipIdx_map_snd, same]

private theorem product_entry {G : Equations} {fs : Body} {p : Factor × Nat}
    (hp : p ∈ fs.zipIdx) : (factor G p.2 p.1,p.2) ∈ (product G fs).zipIdx := by
  apply List.mk_mem_zipIdx_iff_getElem?.mpr
  simp only [product, List.getElem?_map, List.getElem?_zipIdx, List.mem_zipIdx_iff_getElem?.mp hp,
    Nat.zero_add, Option.map_some]

theorem compiled_saturate_pullback (G : Equations) (fs : Body) (valid : Valid fs)
    (render : Factor → Factor)
    (scopes : ∀ g ∈ (compile G fs).2, (render g).1 = g.1)
    (models : ∀ g ∈ (compile G fs).2, ∀ a, Local (render g) a ↔ Local g a)
    (a : Assignment)
    (model : (Periods.saturate (compile G fs).1 ((compile G fs).2.map render)).Holds
      (coordinatesOf G (complete G fs) a)) :
    ∃ s : Periods.Signatures, Periods.shiftedGuard G (complete G fs) a s ∧
      ∀ p ∈ (complete G fs).zipIdx, Moves G p.1 (s p.2) := by
  obtain ⟨s,d,shifted,moves⟩ := (Periods.saturate_models ..).mp model
  refine ⟨s,?_,?_⟩
  · intro q hq
    have row := shifted (guardRow (complete G fs) q,q.2) (guard_idx hq)
    change Periods.linear ((complete G fs).zipIdx.map (fun p => coordinate p.2 q.2))
      (coordinatesOf G (complete G fs) a) +
      Periods.shiftSum ((compile G fs).2.map render) 0 q.2 s = q.1.rhs at row
    rw [guard_linear_coordinates G fs valid q hq,
      shiftSum_congr_length (fs := (compile G fs).2.map render) (gs := complete G fs)
        (by simp [compile, product]) q.2 s] at row
    exact row
  · intro p hp
    let g := factor G p.2 p.1
    have picked : (g,p.2) ∈ (compile G fs).2.zipIdx := product_entry hp
    have used := List.fst_mem_of_mem_zipIdx picked
    have rendered : (render g,p.2) ∈ ((compile G fs).2.map render).zipIdx := by
      rw [List.zipIdx_map]
      exact List.mem_map.mpr ⟨(g,p.2),picked,rfl⟩
    have compiledMoves := localShift_moves (moves _ rendered)
    apply image_moves G (complete G fs) p hp
    intro w sat
    obtain ⟨z,ok,shift⟩ := compiledMoves w ((models g used w).mpr sat)
    refine ⟨z,(models g used z).mp ok,fun q hq => ?_⟩
    simpa only [scopes g used] using shift q hq

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage.compiled_saturate_pullback
