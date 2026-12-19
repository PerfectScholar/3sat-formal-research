import ResidualFanoRectanglePairForestOptimum
import ResidualFanoRectanglePairForestNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.PairForest.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 9500

def row (x y z : Nat) (p q r : Bool) : Clause Nat := [(x,p),(y,q),(z,r)]

def chainTail : CNF Nat := [row 1 2 3 true true true,row 2 3 4 true true true]

def yes : CNF Nat := List.replicate 4 (row 0 1 2 true true true) ++ chainTail

def no : CNF Nat :=
  [row 0 1 2 true true true,row 0 1 2 true true false,
   row 0 1 2 true false true,row 0 1 2 true false false] ++ chainTail

def firstChoice (f : CNF Nat) := f.map (fun c => (choices c).headD [])

theorem same_support : deck yes = deck no := by decide +kernel

theorem first_refuses : forestCheck (supportEdges (firstChoice yes)) = false ∧
    forestCheck (supportEdges (firstChoice no)) = false := by decide +kernel

theorem opposite_decisions : solve yes = some true ∧ solve no = some false := by
  decide +kernel

theorem shifted_opposite : (BinaryHeader.shifted yes).Satisfiable ∧
    ¬ (BinaryHeader.shifted no).Satisfiable := by
  exact ⟨(solve_shifted_exact opposite_decisions.1).mp rfl,fun sat =>
    Bool.noConfusion ((solve_shifted_exact opposite_decisions.2).mpr sat)⟩

def four : CNF Nat := [row 0 1 2 true true true,row 0 1 3 true true true,
  row 0 2 3 true true true,row 1 2 3 true true true]

theorem four_satisfiable : four ∈ NAEEUThreeSAT :=
  ⟨(EUThreeSAT.syntaxCheck_iff four).mp (by decide +kernel),fun v => v < 2,by decide +kernel⟩

theorem four_no_cover : ¬ ∃ tree, Forest tree ∧ covers tree four = true := by
  rw [← build_covers_iff]
  decide +kernel

theorem four_declines : solve four = none := by decide +kernel

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.PairForest.Controls
