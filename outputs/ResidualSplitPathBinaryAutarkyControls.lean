import ResidualSplitPathBinaryAutarky
import ResidualSemanticSupportParityCatalogExamples

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.Controls

open Cslib.Logic.PL Cslib.Complexity

private def ports : List Nat := [17,2,105,31]
private def source : CNF Nat := ParityCatalog.block ports false ++ ParityCatalog.block ports true
private def pristine : CNF Nat := toThreeSAT source
private def link : Nat := (SplitPath.candidates pristine).headD 0
private def otherLink : Nat := ((SplitPath.candidates pristine).drop 1).headD 0

private def positiveSide (port : Nat) : CNF Nat :=
  [[(port,true),(1000,true),(2000,true)],
   [(port,true),(2000,false),(3000,false)],
   [(port,true),(3000,true),(1000,false)]]

private def oppositeSide (port : Nat) : CNF Nat :=
  [[(port,true),(1000,false),(2000,false)],
   [(port,true),(2000,true),(3000,true)],
   [(port,true),(3000,false),(1000,true)]]

private def doubled : CNF Nat := oppositeSide link ++ (positiveSide link ++ pristine)
private def twoPorts : CNF Nat := oppositeSide otherLink ++ (positiveSide link ++ pristine)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem multiple_signed_readers_removed : erase doubled = pristine := by
  decide +kernel

private theorem pristine_rejected : SplitPath.attempt pristine = some false := by
  decide +kernel

theorem multiple_signed_readers_strictly_extend_entry :
    ComponentPeel.attempt doubled = none ∧ attempt doubled = some false := by
  exact ⟨by decide +kernel,attempt_of_erased_reject (by
    rw [multiple_signed_readers_removed]
    exact ComponentPeel.attempt_extends (Subsumption.attempt_extends pristine_rejected))⟩

theorem degree_level_finds_two_boundary_names :
    link ≠ otherLink ∧
    [1000,2000,3000] ∈ TwoTerminal.SignedIncidence.Components.discover
      (twoPorts,atLevel (profile twoPorts) 4) ∧ erase twoPorts = pristine := by
  decide +kernel

private def tied : CNF Nat :=
  [[(4,true),(1,true),(2,true)],[(4,false),(1,false),(2,true)],
   [(5,true),(1,true),(2,false)],[(5,false),(1,true),(2,true)],
   [(4,true)],[(4,false)],[(5,true)],[(5,false)]]

theorem tied_degrees_and_two_ports_can_hide_binary_region :
    passes tied [1,2] = true ∧ levels (profile tied) = [4] ∧ erasedNames tied = [] := by
  decide +kernel

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.Controls
