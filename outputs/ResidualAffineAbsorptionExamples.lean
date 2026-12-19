import ResidualAffineAbsorption

namespace CanonicalResidual.AffineAbsorption.Examples

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Neighbourhood

private def gates : List AffineCertificate.Gate := [(1,2,3,false),(1,2,4,false)]

private def paired (sign : Bool) : Clause Nat := [(3,sign),(4,true)]

private def frame : Clause Nat := [(4,true),(5,true)]

def source (sign : Bool) : CNF Nat := gates.flatMap AffineCertificate.rows ++ [paired sign,frame]

theorem syntactic_detachment_keeps_both :
    MixedAffine.keep (source false) (paired false) = true ∧
    MixedAffine.keep (source true) (paired true) = true := by decide +kernel

theorem absorption_eliminates_private_alias :
    3 ∈ hidden (prepare (source false,[4])) ∧
    reduce (source false,[4]) = ([],[frame]) := by decide +kernel

theorem essential_clause_blocks_that_elimination :
    3 ∉ hidden (prepare (source true,[4])) ∧
    (reduce (source true,[4])).2 = [paired true,frame] := by decide +kernel

end CanonicalResidual.AffineAbsorption.Examples
