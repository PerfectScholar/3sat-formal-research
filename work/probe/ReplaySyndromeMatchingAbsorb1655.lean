import AffineConditionalSyndromeMatchingAbsorbNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.MatchingAbsorb.Replay

set_option maxHeartbeats 5200000
set_option maxRecDepth 14500

def z : Bits := [false,false,false,false]
def a : Bits := [true,false,false,false]
def b : Bits := [false,true,false,false]
def c : Bits := [false,false,true,false]
def d : Bits := [false,false,false,true]
def ad : Bits := [true,false,false,true]

def normal : Blocks := [[z,a,b,c],[z,a,d],[z,a,d]]
def extra : Blocks := List.replicate 6 [z,ad]
def positive : Instance := ([true,true,false,true],normal ++ extra)
def negative : Instance := ([true,true,true,false],normal ++ extra)

def unchecked : Instance :=
  (paint 4 [0,1,3] negative.1,paintBlocks 4 [0,1,3] extra ++ normal)

theorem rank_replay :
    rank (4,normal) [] = 3 ∧
      (List.range 4).map (fun i => rank (4,normal) [i]) = [2,3,3,2] ∧
      absorbed (4,normal) = [0,3] := by
  decide +kernel

theorem projections :
    (prepare positive).2 = List.replicate 6 [z] ++ normal ∧
    (prepare negative).1 = [false,true,true,false] ∧
      MixedMatching.attempt 1 positive = none ∧ MixedMatching.attempt 1 negative = none ∧
      MixedMatching.attempt 1 (prepare positive) = some true ∧
      MixedMatching.attempt 1 (prepare negative) = some false ∧
      MixedMatching.attempt 1 unchecked = some true := by
  decide +kernel

theorem basis_replay : attempt positive = some true ∧ attempt negative = some false := by
  decide +kernel

#eval (rank (4,normal) [], (List.range 4).map (fun i => rank (4,normal) [i]),absorbed (4,normal))
#eval (MixedMatching.attempt 1 positive, MixedMatching.attempt 1 (prepare positive),
  MixedMatching.attempt 1 negative,MixedMatching.attempt 1 (prepare negative),MixedMatching.attempt 1 unchecked)
#eval (attempt positive,attempt negative)

end BooleanWitnessAlgebra.Conditional.Syndrome.MatchingAbsorb.Replay
