import ResidualPairTwoBoundaryNative
import ResidualAffineSignalExteriorSupportCliqueCoreSignedCount

namespace CanonicalResidual.PairProjection.TwoBoundary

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

/-! The two inputs have the same clause supports and the same pinned public values. -/
def coupling (opposite : Bool) : CNF Nat :=
  [[(0,false),(1,true),(2,true)],[(0,false),(1,true),(2,false)],
   [(0,true),(1,false),(2,true)],[(0,true),(1,false),(2,false)],
   [(1,false),(2,true)],[(1,true),(2,false)],
   [(2,false),(3,!opposite),(1,true)],[(2,false),(3,!opposite),(1,false)],
   [(2,true),(3,opposite),(1,true)],[(2,true),(3,opposite),(1,false)]]

def pinned (opposite : Bool) : CNF Nat := [[(0,false)],[(3,false)]] ++ coupling opposite

theorem one_boundary_stalls (opposite : Bool) :
    OneBoundary.next (pinned opposite) = none := by
  cases opposite <;> decide +kernel

theorem opposite_summaries :
    table (pinned false,(1,2)) (0,3) = (true,false,false,true) ∧
      table (pinned true,(1,2)) (0,3) = (false,true,true,false) := by
  decide +kernel

theorem equality_not_independent (left right : Bool → Bool) :
    ¬ ∀ a b, read (true,false,false,true) a b = (left a && right b) := by
  intro split
  have first : (left false && right false) = true := (split false false).symm
  have last : (left true && right true) = true := (split true true).symm
  have absent : (left false && right true) = false := (split false true).symm
  rw [Bool.and_eq_true] at first last
  simp [first.1,last.2] at absent

theorem opposite_answers : solve (pinned false) = some true ∧ solve (pinned true) = some false := by
  decide +kernel

def unaryRelation : CNF Nat :=
  [[(0,true),(1,true)],[(0,true),(1,false)],[(2,true),(3,true)]]

theorem compress_to_unit :
    OneBoundary.boundary (unaryRelation,(1,2)) = [0,3] ∧
      summary (unaryRelation,(1,2)) = some [[(0,true)]] := by
  decide +kernel

def dense : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)],
   [(1,true),(2,true),(3,true)],[(1,false),(2,false),(3,false)],
   [(2,true),(3,true),(4,true)],[(2,false),(3,false),(4,false)],
   [(3,true),(4,true),(0,true)],[(3,false),(4,false),(0,false)],
   [(4,true),(0,true),(1,true)],[(4,false),(0,false),(1,false)]]

theorem dense_stalls : next dense = none ∧ solve dense = none := by
  decide +kernel

theorem dense_sat : dense.Satisfiable :=
  ⟨fun v => v == 0 || v == 2,by decide +kernel⟩

end Controls
end CanonicalResidual.PairProjection.TwoBoundary
