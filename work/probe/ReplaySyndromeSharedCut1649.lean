import AffineConditionalSyndromeSharedCutNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut.Replay

set_option maxHeartbeats 4800000
set_option maxRecDepth 14500

def base : Bits := [false,false,false]
def shared : Bits := [true,false,false]
def x : Bits := [false,true,false]
def y : Bits := [false,false,true]

def disjoint : Cut := ([false,true,true],[[base,x]],[[base,y]])

def positive : Cut := ([false,true,true],[[base,shared,x]],[[base,shared,y]])

def negative : Cut := ([true,true,true],positive.2.1,positive.2.2)

def twoShared : Cut :=
  let z := [false,false,false,false]
  let a := [true,false,false,false]
  let b := [false,true,false,false]
  ([false,false,true,true],[[z,a,b,[false,false,true,false]]],[[z,a,b,[false,false,false,true]]])

private def trace (k : Nat) (q : Cut) :=
  let norm := normalize q
  let hint := propose norm
  ((CoordinateComponents.layout ((BasisComponents.transform
    (norm.1,norm.2.1 ++ norm.2.2) (BasisComponents.basis (norm.1,norm.2.1 ++ norm.2.2))).2)).map List.length,
    validate norm hint,hint.2,
    (enumerate norm.1.length k hint.2).map fun h =>
      let p := endpoints norm hint h
      (BasisComponents.solve (p.1,norm.2.1),BasisComponents.solve (p.2,norm.2.2)),
    attempt k q)

theorem zero_rank_control : (propose (normalize disjoint)).2 = [] ∧ attempt 0 disjoint = some true := by
  decide +kernel

theorem common_direction_controls :
    (propose (normalize positive)).2 = [shared] ∧
      (propose (normalize negative)).2 = [shared] ∧
      attempt 1 positive = some true ∧ attempt 1 negative = some false := by
  decide +kernel

theorem both_rank_limits : attempt 1 twoShared = none ∧ attempt 2 twoShared = some true := by
  decide +kernel

theorem scan_replays :
    scan 1 (positive.1,positive.2.1 ++ positive.2.2) = some true ∧
      scan 1 (negative.1,negative.2.1 ++ negative.2.2) = some false := by
  decide +kernel

#eval trace 0 disjoint
#eval trace 1 positive
#eval trace 1 negative
#eval trace 2 twoShared

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut.Replay

