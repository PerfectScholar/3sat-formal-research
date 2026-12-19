import ResidualColourNeighbourhoodBoundaryNAEGraphCover
import ResidualColourNeighbourhoodBoundaryNAEStall

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

private theorem bank_consequences {f : CNF Nat} (width : f.IsExactThreeDistinct) :
    SiteConsequences (bank f) := by
  intro s used F contains a
  rcases bank_origin used with rfl | rfl | ⟨v,_,rfl⟩ | ⟨r,i,index,rfl⟩
  · exact contains a (reference_fit (fun _ => source_palette_ports) (fun _ _ => signed_paint_binary a _))
  · exact contains a (signed_palette_support a _)
  · exact contains a (signed_wire_support a v)
  · have row : r ∈ f := List.mem_iff_getElem?.mpr ⟨i,index⟩
    have qIn : triangleSite (clausePorts r) ∈ image f :=
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem row))
    exact all_site_consequences width qIn
      (fun b h => contains b ((private_triangle_local i r (signedPaint b)).mpr h)) a

theorem covered_affine_rounds_stay_undecided {f : CNF Nat} (width : f.IsExactThreeDistinct) (nonempty : f ≠ [])
    (rounds : Nat) :
    fromBase ((fun b => joined b (refine b ((bank f).map siteTable)))^[rounds]
      (commonBase ((bank f).map siteTable))) ((bank f).map siteTable) = none := by
  let tables := (bank f).map siteTable
  let next (b : AffineRows.Equations) := joined b (refine b tables)
  have legal s (used : s ∈ bank f) := bank_legal used
  have closure := bank_consequences width
  have invariant (i : Nat) (a : Nat → Bool) : (next^[i] (commonBase tables)).Holds (canonical a) := by
    induction i generalizing a with
    | zero => exact common_base_of_site_consequences legal closure a
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact affine_round_of_site_consequences legal closure ih a
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp used
  obtain ⟨a,forbidden⟩ := some_uniform_word width used
  have bad : ¬ LocalFit (privateTriangle i r) (signedPaint a) :=
    fun yes => forbidden ((private_triangle_local i r _).mp yes)
  exact context_of_site_consequences_stays_undecided legal closure (indexed_site index) bad (invariant rounds)

theorem covered_join_stays_undecided {f : CNF Nat} (width : f.IsExactThreeDistinct) (nonempty : f ≠ []) :
    Join.solve (bank f) = none :=
  covered_affine_rounds_stay_undecided width nonempty 0

theorem covered_matched_replays :
    ColourApexFold.Colourable (graph (bank positiveSample)) 3 ∧
      ¬ ColourApexFold.Colourable (graph (bank negativeSample)) 3 ∧
      Join.solve (bank positiveSample) = none ∧ Join.solve (bank negativeSample) = none := by
  have hp := (EUThreeSAT.syntaxCheck_iff positiveSample).mp (by decide)
  have hn := (EUThreeSAT.syntaxCheck_iff negativeSample).mp (by decide)
  obtain ⟨positive,negative,_,_⟩ := matched_nae_images_stay_undecided
  exact ⟨(proper_graph_represented hp).mpr ((represented_bank_iff _).mpr positive),
    fun yes => negative ((represented_bank_iff _).mp ((proper_graph_represented hn).mp yes)),
    covered_join_stays_undecided hp (by decide),covered_join_stays_undecided hn (by decide)⟩

#print axioms covered_affine_rounds_stay_undecided
#print axioms covered_join_stays_undecided
#print axioms covered_matched_replays

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage
