import ResidualAffineBinaryAbsorptionNative

namespace CanonicalResidual.AffineBinaryAbsorption.Examples

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin

private def binaryFrame : CNF Nat := [[(2,false),(3,true)],[(3,false),(2,true)]]

private def target (sign : Bool) : Clause Nat := [(1,sign),(4,true),(5,true)]

def source (sign : Bool) : CNF Nat :=
  AffineCertificate.rows (1,2,3,false) ++ binaryFrame ++ [target sign]

private def absorbed (sign : Bool) := AffineAbsorption.reduce (source sign,[])

theorem separate_tests_do_not_discharge :
    target false ∈ (absorbed false).2 ∧
    proves ([],binaryFrame) (target false) = false ∧
    AffineWidthTwo.replace (absorbed false).1 = none := by decide +kernel

theorem joint_test_hides_the_parity_terminal :
    (prune (absorbed false)).2 = binaryFrame ∧
    AffineAbsorption.project (prune (absorbed false),[]) = ([],binaryFrame) ∧
    decideCNF (source false) = some true := by decide +kernel

theorem opposite_sign_remains :
    target true ∈ (prune (absorbed true)).2 ∧ decideCNF (source true) = none := by decide +kernel

end CanonicalResidual.AffineBinaryAbsorption.Examples
