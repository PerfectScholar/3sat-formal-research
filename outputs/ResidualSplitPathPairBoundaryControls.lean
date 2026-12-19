import ResidualSplitPathPairBoundary
import ResidualSemanticSupportParityCatalogExamples

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.PairBoundary.Controls

open Cslib.Logic.PL Cslib.Complexity

private def tied : CNF Nat :=
  [[(4,true),(1,true),(2,true)],[(4,false),(1,false),(2,true)],
   [(5,true),(1,true),(2,false)],[(5,false),(1,true),(2,true)],
   [(4,true)],[(4,false)],[(5,true)],[(5,false)]]

private def separatePairs : CNF Nat :=
  [[(4,true),(1,true),(2,true)],[(4,false),(1,false),(2,true)],
   [(5,true),(2,true),(3,true)],[(5,false),(2,false),(3,true)],
   [(6,true),(3,true),(1,true)],[(6,false),(3,false),(1,true)],
   [(4,true)],[(4,false)],[(5,true)],[(5,false)],[(6,true)],[(6,false)]]

theorem equal_degree_fixture_uses_one_pair :
    BinaryAutarky.erasedNames tied = [] ∧
    seedComponent tied (index tied) (1,2) = [1,2] ∧
    erase tied = [[(4,true)],[(4,false)],[(5,true)],[(5,false)]] := by
  decide +kernel

theorem different_boundary_pairs_escape :
    passes separatePairs [1,2,3] = true ∧ levels (profile separatePairs) = [4] ∧
    BinaryAutarky.erasedNames separatePairs = [] ∧ erasedNames separatePairs = [] := by
  decide +kernel

def fan (n : Nat) : CNF Nat :=
  (List.range n).map fun i => [(0,true),(1,false),(i+2,true)]

theorem fan_excludes_all_boundary_names (n : Nat) :
    ∀ i < n, containsThird (index (fan n)) (0,1) (i+2) = true := by
  intro i hi
  refine third_exact.mpr ⟨by omega,by omega,by decide,[(0,true),(1,false),(i+2,true)],?_,?_⟩
  · exact List.mem_map_of_mem (List.mem_range.mpr hi)
  · simp

private def ports : List Nat := [17,2,105,31]
private def source : CNF Nat := ParityCatalog.block ports false ++ ParityCatalog.block ports true
private def pristine : CNF Nat := toThreeSAT source
private def x : Nat := (SplitPath.candidates pristine).headD 0
private def y : Nat := ((SplitPath.candidates pristine).drop 1).headD 0
private def noise : CNF Nat :=
  [[(x,true),(1000,true),(2000,true)],[(x,false),(1000,false),(2000,true)],
   [(y,true),(1000,true),(2000,false)],[(y,false),(1000,true),(2000,true)]]
private def raw : CNF Nat := noise ++ pristine

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem split_fixture_has_tied_boundary :
    x ≠ y ∧ degree raw x = 4 ∧ degree raw y = 4 ∧
      degree raw 1000 = 4 ∧ degree raw 2000 = 4 := by
  decide +kernel

theorem pair_erasure_restores_split_clauses : erase raw = pristine := by
  decide +kernel

private theorem pristine_rejected : SplitPath.attempt pristine = some false := by
  decide +kernel

theorem pair_erasure_strictly_extends_split_entry :
    BinaryAutarky.attempt raw = none ∧ attempt raw = some false := by
  exact ⟨by decide +kernel,attempt_of_erased_reject (by
    rw [pair_erasure_restores_split_clauses]
    exact BinaryAutarky.attempt_extends
      (ComponentPeel.attempt_extends (Subsumption.attempt_extends pristine_rejected)))⟩

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.PairBoundary.Controls
