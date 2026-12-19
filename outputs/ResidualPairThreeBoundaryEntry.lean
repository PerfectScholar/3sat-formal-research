import ResidualPairThreeBoundaryNative
import ResidualPairTwoBoundaryEntry

namespace CanonicalResidual.PairProjection.ThreeBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.RelativeBorder (phases Distinct names phaseOf)
open CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.SignedCount
  (binary binary_exact binary_poly)

def solve (f : CNF Nat) : Option Bool := binary (reduce f)

theorem solve_exact {f : CNF Nat} {b : Bool} (found : solve f = some b) :
    b = true ↔ f.Satisfiable :=
  (binary_exact found).trans (reduce_exact f)

theorem solve_of_binary_residual {f : CNF Nat}
    (width : ∀ c ∈ reduce f,c.length ≤ 2) : ∃ b, solve f = some b := by
  have within : AffineSignalProjection.fits (reduce f) = true := List.all_eq_true.mpr
    (fun c hc => decide_eq_true (width c hc))
  exact ⟨TwoSAT.solve (reduce f),by simp [solve,binary,within]⟩

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption encBool) :=
  binary_poly.comp reduce_poly

namespace Controls

def binaryTable := phases.filter fun s => s.1 || s.2.1

def parityTable := phases.filter fun s => xor (xor s.1 s.2.1) s.2.2

theorem cube_counts :
    (uncovered (0,1,2) binaryTable).length = 0 ∧
      (uncovered (0,1,2) parityTable).length = 4 := by
  decide +kernel

theorem parity_needs_four {f : CNF Nat}
    (scope : ∀ r ∈ f,∀ l ∈ r,l.1 ∈ names (0,1,2))
    (exactly : ∀ a,f.eval a = true ↔ phaseOf (0,1,2) a ∈ parityTable) :
    4 ≤ (wide f).length := by
  rw [← cube_counts.2]
  exact wide_count_lower (by simp [CanonicalResidual.ProjectionWidth.RelativeBorder.Distinct] :
    Distinct (0,1,2)) scope exactly

open TwoBoundary.Controls (dense)

def conflict : CNF Nat :=
  dense ++ [[(0,true),(1,true),(2,false)],[(0,true),(1,false),(2,true)],[(0,false),(1,true),(2,true)],
            [(0,true),(1,false),(2,false)],[(0,false),(1,true),(2,false)],[(0,false),(1,false),(2,true)]]

theorem two_boundary_stalls : TwoBoundary.solve dense = none ∧ TwoBoundary.solve conflict = none := by
  decide +kernel

theorem opposite_answers : solve dense = some true ∧ solve conflict = some false := by
  decide +kernel

def denseSix : CNF Nat :=
  let vertices := List.range 6
  vertices.flatMap fun i => vertices.flatMap fun j => vertices.flatMap fun k =>
    if i < j ∧ j < k then
      [[(i,true),(j,false),(k,false)],[(i,false),(j,true),(k,true)]]
    else []

theorem wider_boundary_stalls : next denseSix = none ∧ solve denseSix = none := by
  decide +kernel

theorem wider_boundary_sat : denseSix.Satisfiable := ⟨fun _ => true,by decide +kernel⟩

end Controls
end CanonicalResidual.PairProjection.ThreeBoundary
