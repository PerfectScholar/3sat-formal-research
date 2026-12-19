import ResidualTernaryPairEvidence

namespace CanonicalResidual.TernaryPairEvidence

open Cslib.Logic.PL

private def repeated : CNF Nat :=
  [[(1,true),(2,false),(3,true)],[(3,true),(2,false),(1,true)],[(1,true),(2,false),(3,true)]]

private def vetoed : CNF Nat :=
  [[(1,true),(2,false),(3,true)],[(1,true),(2,false),(4,true)],[(1,true),(2,true),(5,true)]]

private def odd : CNF Nat :=
  [[(1,true),(2,true),(30,true)],[(1,true),(2,true),(31,true)],
   [(2,true),(3,true),(32,true)],[(2,true),(3,true),(33,true)],
   [(3,true),(1,false),(34,true)],[(3,true),(1,false),(35,true)]]

private def name (i : Nat) : Nat := i+10
private def bit (i : Nat) : Bool := i%2 == 0

private def chain : CNF Nat := (List.range 7).flatMap fun i =>
  let tail := if bit i then 100 else 102
  let a := (name i,bit i)
  let b := (name (i+1),bit (i+1))
  [[a,b,(tail,true)],[a,b,(tail+1,false)]]

private def signedPairs (b : Bool) (tail : Nat) (pairs : List (Nat × Nat)) : CNF Nat :=
  pairs.map fun p => [(name p.1,b),(name p.2,b),(tail,b)]

private def source : CNF Nat :=
  [[(100,true),(101,true),(102,true)],[(103,true),(104,true),(105,true)],
   [(100,false),(103,false),(104,false)],[(101,false),(102,false),(105,false)]]

private def demo : CNF Nat :=
  chain ++ signedPairs false 104 [(0,3),(2,5),(4,7),(6,1)] ++
    signedPairs true 105 [(0,5),(2,7),(4,1),(6,3)] ++ source

#guard evidence repeated = []
#guard evidence vetoed = []
#guard SupportBlindReduction.nativeShapeCheck odd && odd.eval (fun _ => true)
#guard ParityReach.selfConflict (evidence odd,[])
#guard ParityReach.offer (odd,evidence odd) (1,true) = none
#guard SupportBlindReduction.nativeShapeCheck demo && demo.length == 26
#guard ParityReach.discover demo = none
#guard UniformAutarky.step demo false = demo && UniformAutarky.step demo true = demo
#guard discover demo = some source
#guard
  let es := evidence demo
  let changed := evidence (demo.reverse.map List.reverse)
  es.all changed.contains && changed.all es.contains

end CanonicalResidual.TernaryPairEvidence
