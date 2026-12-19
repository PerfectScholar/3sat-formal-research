import ResidualNAESelectorMotifNative
import ResidualNAESelectorMotifDense

namespace CanonicalResidual.LiteralSelector.NAEMotif

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def solve (f : CNF Nat) : Option Bool := PairProjection.FourBoundary.solve (reduce f)

theorem solve_exact {f : CNF Nat} {b : Bool} (found : solve f = some b) :
    b = true ↔ f.Satisfiable :=
  (PairProjection.FourBoundary.solve_exact found).trans (reduce_sat f)

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption encBool) :=
  PairProjection.FourBoundary.solve_poly.comp reduce_poly

namespace Controls

set_option maxHeartbeats 1400000

private def motif4 : Witness := ((0,true),(1,true),(2,true),(3,true))

def contrast (opposite : Bool) : CNF Nat :=
  [[(0,true)],[(1,false)]] ++
  nae (0,true) (1,false) (2,false) ++ nae (0,true) (1,false) (3,false) ++
  nae (1,!opposite) (2,false) (3,false)

theorem rearranged_recognized : valid ((motif motif4).map List.reverse) motif4 = true := by
  decide +kernel

theorem opposite_answers :
    valid (contrast false) motif4 = true ∧ valid (contrast true) motif4 = false ∧
      solve (contrast false) = some false ∧ solve (contrast true) = some true := by
  decide +kernel

theorem dense_seven : dense 7 = PairProjection.FourBoundary.Controls.denseSeven := by
  decide +kernel

theorem old_fixed_now_decides : PairProjection.FourBoundary.solve (dense 7) = none ∧
    solve (dense 7) = some true := by
  constructor
  · rw [dense_seven]
    exact PairProjection.FourBoundary.Controls.wider_boundary_stalls.2
  · decide +kernel

end Controls
end CanonicalResidual.LiteralSelector.NAEMotif
