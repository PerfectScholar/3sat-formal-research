import AffineConditionalSyndromeMixedMatchingNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.MixedMatching.Replay

open Cslib Cslib.BitString

set_option maxHeartbeats 6500000
set_option maxRecDepth 20000

def z : Bits := [false,false,false]
def x : Bits := [true,false,false]
def y : Bits := [false,true,false]
def w : Bits := [false,false,true]
def xy : Bits := [true,true,false]
def repeated : Blocks := List.replicate 8 [z,xy]

def positive : Instance := ([true,true,true],[[z,x],[z,y,w]] ++ repeated)
def negative : Instance := ([false,true,true],[[z,x,y,w]] ++ repeated)

theorem repeated_states :
    collect 2 positive.1 (exceptional positive) (ordinary positive) = some [z,xy] ∧
      (exceptional positive).length = 8 ∧ SharedCut.rank (exceptional positive).flatten = 1 := by
  decide +kernel

theorem decisions :
    attempt 1 positive = none ∧ attempt 2 positive = some true ∧
      attempt 2 negative = some false ∧ UnitMatching.attemptInBasis positive = none ∧
      attemptInBasis positive = some true ∧ attemptInBasis negative = some false := by
  decide +kernel

def pick (m j : Nat) : Bits := (List.range m).map (fun i => i == j)

def privateFamily (n : Nat) : Instance :=
  let size := n+1
  let zero := List.replicate size false
  let common := pick size 0
  (List.replicate size true,[zero,common] ::
    ((List.range n).map fun i =>
      let own := pick size (i+1)
      [zero,own,listXor size [common,own]]))

def ranks (q : Instance) : List Nat :=
  let bad := exceptional q
  (List.range (bad.length+1)).map fun i =>
    SharedCut.overlap (q.1,bad.take i,bad.drop i ++ ordinary q)

theorem private_coordinates :
    SharedCut.rank (exceptional (privateFamily 5)).flatten = 6 ∧
      ranks (privateFamily 5) = [0,1,1,1,1,1] ∧ attempt 2 (privateFamily 5) = some true := by
  decide +kernel

#eval (collect 2 positive.1 (exceptional positive) (ordinary positive), attempt 1 positive, attempt 2 positive, attempt 2 negative)
#eval (SharedCut.rank (exceptional (privateFamily 12)).flatten,ranks (privateFamily 12),
  UnitMatching.attemptInBasis (privateFamily 12),attemptInBasis (privateFamily 12))

end BooleanWitnessAlgebra.Conditional.Syndrome.MixedMatching.Replay
