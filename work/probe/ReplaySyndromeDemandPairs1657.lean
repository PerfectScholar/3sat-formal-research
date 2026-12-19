import AffineConditionalSyndromeDemandPairMatchingNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.DemandPairs.Replay

set_option maxHeartbeats 6500000
set_option maxRecDepth 18000

def unit (m j : Nat) : Bits := (List.range m).map (fun i => i == j)
def joint (m j k : Nat) : Bits := (List.range m).map (fun i => (i == j) || (i == k))

def linked (n : Nat) : Instance :=
  let m := 2*n
  let zero := List.replicate m false
  let ids := List.range n
  let regular := ids.map (fun i => [zero,unit m (2*i),unit m (2*i+1)])
  let exceptional := ids.map (fun i => [zero,joint m (2*i) (2*i+1)])
  ((List.range m).map (fun i => i%2 == 0),regular ++ exceptional)

theorem joint_replay :
    DemandEnvelope.lower (linked 2) = [false,false,false,false] ∧
      DemandEnvelope.upper (linked 2) = [true,true,true,true] ∧
      possible (linked 2,(0,1),(true,false)) = true ∧
      possible (linked 2,(0,1),(false,true)) = true ∧
      possible (linked 2,(0,1),(true,true)) = false ∧
      possible (linked 2,(0,2),(true,true)) = true := by
  decide +kernel

theorem mixed_replay :
    DemandEnvelope.shortcut (linked 2) = none ∧ MixedMatching.attempt 2 (linked 2) = none ∧
      representativeMask (context (linked 2)) = [true,false,true,false] ∧
      accepts (linked 2) = true ∧ attemptInBasis (linked 2) = some true := by
  decide +kernel

def triple : Instance :=
  ([true,true,true],List.replicate 2
    [[false,false,false],[true,false,false],[false,true,false],[false,false,true]])

def sometimesConflicting : Instance :=
  ([true,true],[[[false,false],[true,false],[false,true]],[[false,false],[true,true]]])

theorem negative_controls :
    consistent triple = true ∧
      DemandEnvelope.checkDemand triple (representativeMask (context triple)) = false ∧
      accepts triple = false ∧
      possible (sometimesConflicting,(0,1),(true,true)) = true ∧
      accepts sometimesConflicting = false ∧ solve sometimesConflicting = some true := by
  decide +kernel

#eval (DemandEnvelope.shortcut (linked 5), MixedMatching.attempt 16 (linked 5),
  representativeMask (context (linked 5)),accepts (linked 5))
#eval (consistent triple,accepts triple,accepts sometimesConflicting,solve sometimesConflicting)

end BooleanWitnessAlgebra.Conditional.Syndrome.DemandPairs.Replay
