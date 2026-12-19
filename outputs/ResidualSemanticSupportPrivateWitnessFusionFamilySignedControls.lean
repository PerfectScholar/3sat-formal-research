import ResidualSemanticSupportPrivateWitnessFusionFamilySignedReach
import ResidualSemanticSupportPrivateWitnessFusionFamilySignedResolve

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed.Controls

open Cslib.Logic.PL

private def replay (n : Nat) : Nat × Nat × Nat × Nat × List Nat × Option Bool :=
  -- source_fixed identifies this board with the result of sparse preprocessing.
  let ts := initial (Join.fromCNF (input n))
  let masks := List.range (2^n)
  let paths := masks.map fun mask => selected (fun i : Fin n => mask.testBit i.val)
  let keys := paths.map (fun ps => ((run ts ps).map Prod.snd).mergeSort (· ≤ ·))
  let peak := paths.foldl (fun size ps =>
    (prefixes ts ps).foldl (fun lim t => max lim (bits t)) size) 0
  ((PureSweep.sweep (input n)).length,keys.dedup.length,peak,2*bits ts,
    (SinglePairPivot.prepare (input n)).distinctVars,resolveOne (input n))

/-- info: [(4, 2, 7463, 13264, [], some true), (8, 4, 24710, 43872, [], some true), (12, 8, 51741, 91824, [], some true)] -/
#guard_msgs in
#eval [1,2,3].map replay

theorem negative_control : resolveOne [[(0,true)],[(0,false)]] = some false := by decide +kernel

theorem decline_control : resolveOne
    [[(0,false),(1,false)],[(0,false),(1,true)],[(0,true),(1,false)],[(0,true),(1,true)]] = none := by
  decide +kernel

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed.Controls
