import ResidualSplitPathCatalog

namespace CanonicalResidual.SemanticSupport.SplitPath.Controls

open Cslib.Logic.PL Cslib.Complexity

private def source : CNF Nat := [[(4,true),(1,false),(9,true),(2,false)]]

private def unrelated : CNF Nat := [[(1000,true),(2000,false)],[(1000,false),(2000,true)]]

private def mixed : CNF Nat := unrelated ++ toThreeSAT source

private def recovered : Clause Nat := [(8,true),(2,false),(18,true),(4,false)]

theorem local_path_survives_unrelated_link_cycle :
    SplitRetag.attempt mixed = none ∧ recovered ∈ materialize mixed := by
  decide +kernel

private def missingSide : CNF Nat := unrelated ++ (toThreeSAT source).take 1

theorem missing_side_is_not_joined : recovered ∉ materialize missingSide := by
  decide +kernel

end CanonicalResidual.SemanticSupport.SplitPath.Controls
