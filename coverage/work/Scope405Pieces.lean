import ResidualScopeConsistencyNative
import DirectRecognitionNative
open Cslib.Logic.PL Cslib.Complexity CanonicalResidual CanonicalResidual.Coverage
open PhaseJoin.Cofactor.HornBlock ProjectionWidth.ChoiceBipartite.SideProjection
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option profiler true
set_option profiler.threshold 100
def f : CNF Nat := [[(0,false),(3,false)],[(1,false),(4,false)],[(2,false),(5,false)],[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)]]

theorem s1 : ScopeConsistency.checkOrder ((ScopeConsistency.tables f).map Prod.fst) = false := by decide +kernel
theorem s2 : ScopeInterface.edges f = [] := by decide +kernel
theorem s3 : SameScopeTrim.cachedLowered f = f := by decide +kernel
theorem s4 : PairReadback.terminal f = none := by decide +native
theorem s5 : Orientation.decideHorn f = none := by decide +native

