import ResidualAffineSignalExteriorSupportCliqueCoreSignedCount

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.SignedCount.Controls

open Cslib Cslib.Logic.PL
open CanonicalResidual.TwoTerminal
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize)

set_option maxRecDepth 15700
set_option maxHeartbeats 12000000

private def triangle (closed : Bool) : CNF Nat :=
  [[(0,true),(2,false),(4,true)],[(1,true),(0,false),(5,true)],[(2,closed),(1,false),(6,true)]]

theorem cycle_and_path : SignedIncidence.ComponentCount.compile (triangle true) = [] ∧
    SignedIncidence.ComponentCount.compile (triangle false) = [[(4,true),(5,true),(2,false),(6,true)]] := by decide +kernel

theorem duplicate_loop_is_one_row : SignedIncidence.ComponentCount.project
    ([[(0,true),(0,false),(7,true)],[(0,true),(0,false),(7,true)]] : CNF Nat) [0] = [] := by decide +kernel

private def source (positive : Bool) : CNF Nat :=
  triangle true ++ [[(8,true)],[(8,positive)]]

private def raw (positive : Bool) : CNF Nat := Encoding.encode 2 (source positive)

theorem old_entries_decline (positive : Bool) : PolarQuotient.solveCNF 2 (raw positive) = none := by
  have polar : PolarQuotient.run (raw positive) = none := by cases positive <;> decide +kernel
  rw [PolarQuotient.solveCNF,polar,Option.orElse_none]
  exact Encoding.encode_undecided 2 (source positive)

theorem counted_entry_answers (positive : Bool) : solveCNF 2 (raw positive) = some positive := by
  have checked : run (Encoding.prepare 2 (legalize (source positive))) = some positive := by
    cases positive <;> decide +kernel
  rw [solveCNF,raw,Encoding.encode,Encoding.rendered_recognizes,Option.bind_some,solve,checked]
  rfl

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.SignedCount.Controls
