import ResidualNAEQuadraticSignedCliqueDirect
import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedCliqueControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.SignedCliqueDirect.Controls

open Cslib.Logic.PL
open Iteration (Feasible)
open CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
open CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedCliqueClosure.Controls (switched bridge)
set_option maxHeartbeats 25000000
set_option maxRecDepth 40000

def rows : List Coupling :=
  ((ParityCore.SignedClique.cliquePins switched).map (fun p=>(p.1,if p.2 then 1 else -1)))++
  [(bridge.1,1),((12,12),7)]

def mixed : Energy := (3,rows)

theorem bypasses_bank :
    aggregateParityDecide 3 mixed=none ∧ decideDirect 3 mixed=some false := by decide +kernel

theorem mixed_exact_threshold : Budget.floor rows = -4 ∧ target mixed=7 := by decide +kernel

def sat : Energy := (5,[((1,2),-2),((2,2),7)])

theorem signed_sat : decideDirect 3 sat=some true ∧ unified 3 sat=some true := by decide +kernel

#print axioms bypasses_bank
#print axioms mixed_exact_threshold
#print axioms signed_sat

end CanonicalResidual.NAE.QuadraticStar.Batch.SignedCliqueDirect.Controls

