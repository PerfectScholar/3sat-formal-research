import ResidualColourNeighbourhoodBoundaryNAEWeightedParityEventClosure
import ResidualColourNeighbourhoodBoundaryNAEWeightedFiveCycleBarrier

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityEventClosure.FanoBarrier

open Cslib.Logic.PL
open CanonicalResidual.NAE.QuadraticStar.Batch
open FiveCycleBarrier (edge)

set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

def formula : WeightedFormula :=
  [edge 1 2,edge 2 3,edge 3 1,
   edge 1 4,edge 4 5,edge 5 1,
   edge 1 6,edge 6 7,edge 7 1,
   edge 2 4,edge 4 6,edge 6 2,
   edge 2 5,edge 5 7,edge 7 2,
   edge 3 4,edge 4 7,edge 7 3,
   edge 3 5,edge 5 6,edge 6 3]

def config : EventCfg := initialConfig (ParitySaturation.trace formula)

theorem true_lower (a : Nat→Bool) : 9≤cost formula a := by
  cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;> cases h4 : a 4 <;>
    cases h5 : a 5 <;> cases h6 : a 6 <;> cases h7 : a 7 <;>
    simp [formula,edge,cost,penalty,Clause.eval_cons,Clause.eval_nil,Literal.eval,h1,h2,h3,h4,h5,h6,h7]

theorem exhausted :
    ParityAccount.scaledLower formula=14 ∧
    config.1=[] ∧ (config.2.map List.length)=List.replicate 7 3 := by decide +kernel

theorem unchanged :
    ParityCore.Trace.pairwise config.1 config.2=true ∧
    ParityCore.Trace.EventClosure.step (ParityCore.Trace.EventClosure.poolOf config) config=config := by decide +kernel

theorem closure_pending :
    solveClosed 3 formula 7=none := by decide +kernel

#print axioms true_lower
#print axioms exhausted
#print axioms unchanged
#print axioms closure_pending

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityEventClosure.FanoBarrier
