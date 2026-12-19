import ResidualBinaryTorsoArticulationSweep

namespace CanonicalResidual.BinaryTorsoPath.Articulation.Contraction.Sweep

open Cslib.Logic.PL Cslib.Complexity

private def connectedPairs : CNF Nat :=
  [[(0,true),(1000,true)]] ++ joinedRings ++ joinedRings.relabel (· + 1000)

private def replay : Nat → CNF Nat → List (Option Nat × Nat)
  | 0,f => [(none,f.length)]
  | n+1,f =>
    (pick f).elim [(none,f.length)] (fun p =>
      (some p.1,f.length) :: replay n (replace ((f,p.1),p.2)))

-- The connector stays after contracting the first cluster of rings.
-- The next productive boundary is in the other cluster.
#eval replay 4 connectedPairs

end CanonicalResidual.BinaryTorsoPath.Articulation.Contraction.Sweep
