import ResidualPairFourBoundaryNative
import ResidualPairThreeBoundaryEntry

namespace CanonicalResidual.PairProjection.FourBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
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

set_option maxHeartbeats 1500000

def gate : CNF Nat := [[(0,true),(1,true),(4,true)],[(2,true),(3,true),(4,false)]]

def context (hit : Bool) : CNF Nat := [(0,!hit),(1,hit),(2,hit)] :: gate

theorem raw_query_declines : tryFour (gate,(4,4)) (0,1,2,3) = none := by
  decide +kernel

theorem same_support_context :
    tryFour (context false,(4,4)) (0,1,2,3) = none ∧
      tryFour (context true,(4,4)) (0,1,2,3) = some [[(1,true),(2,true),(3,true)]] := by
  decide +kernel

theorem excluded_neighbor_is_dead :
    (false,false,false,false) ∈ tagged (observe (context true,(4,4)) (0,1,2,3)) false ∧
      (true,false,false,false) ∉ tagged (observe (context true,(4,4)) (0,1,2,3)) true := by
  decide +kernel

open ThreeBoundary.Controls (denseSix)

def pinned : CNF Nat := [[(0,false)],[(1,true)],[(2,true)]] ++ denseSix

theorem previous_dense_pair :
    OneBoundary.boundary (denseSix,(0,1)) = [2,3,4,5] ∧
      tryFour (denseSix,(0,1)) (2,3,4,5) = some [] := by
  decide +kernel

theorem dense_pair_without_exterior :
    let e := (2,3,4,5)
    let t : Observed := phases.map fun s => (s,OneBoundary.canExtend (denseSix,(0,1)) (assignment e s))
    compile e (tagged t true) (tagged t false) = none := by
  decide +kernel

theorem dense_answers : solve denseSix = some true ∧ solve pinned = some false := by
  decide +kernel

def denseSeven : CNF Nat :=
  let vs := List.range 7
  vs.flatMap fun i => vs.flatMap fun j => vs.flatMap fun k =>
    if i < j ∧ j < k then
      [[(i,true),(j,false),(k,false)],[(i,false),(j,true),(k,true)]]
    else []

theorem wider_boundary_stalls : next denseSeven = none ∧ solve denseSeven = none := by
  decide +kernel

theorem wider_boundary_sat : denseSeven.Satisfiable := ⟨fun _ => true,by decide +kernel⟩

end Controls
end CanonicalResidual.PairProjection.FourBoundary
