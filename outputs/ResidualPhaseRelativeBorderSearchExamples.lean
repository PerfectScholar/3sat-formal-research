import ResidualPhaseRelativeBorderSearchRun
import ResidualPhaseRelativeBorderMinimumExamples

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Search

open Cslib.Logic.PL
open PhaseJoin.Cofactor

theorem example_region_found : exampleRegion ∈ regions exampleFormula := by decide

theorem example_detected : (detectThree exampleFormula).isSome = true := by
  obtain ⟨out,hit⟩ := Option.isSome_iff_exists.mp Minimum.example_reduce_fits
  exact detectThree_complete example_region_found hit

private def joinedFormula : CNF Nat := exampleFormula ++ [[(3,false),(4,true)]]

theorem example_shared_interior : interiors joinedFormula exampleRegion.1 = [[3,4]] := by decide

theorem example_shared_seeds :
    let q := query joinedFormula exampleRegion.1
    Blocks.offer (fuel q) q 3 = [3,4] ∧ Blocks.offer (fuel q) q 4 = [3,4] := by decide

end CanonicalResidual.ProjectionWidth.RelativeBorder.Search
