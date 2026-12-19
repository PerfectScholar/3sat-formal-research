import AffineConditionalSyndromeEnvelopeReductionNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.DemandEnvelope.Replay

set_option maxHeartbeats 6300000
set_option maxRecDepth 18000

def z : Bits := [false,false,false,false,false]
def a : Bits := [true,false,false,false,false]
def b : Bits := [false,true,false,false,false]
def c : Bits := [false,false,true,false,false]
def d : Bits := [false,false,false,true,false]
def e : Bits := [false,false,false,false,true]
def ac : Bits := [true,false,true,false,false]
def ab : Bits := [true,true,false,false,false]
def acd : Bits := [true,false,true,true,false]
def ade : Bits := [true,false,false,true,true]
def cd : Bits := [false,false,true,true,false]
def acde : Bits := [true,false,true,true,true]
def normal : Blocks := [[z,a,b],[z,c,d,e]]

def earlyYes : Instance := (d,[[z,a],[z,c],[z,d],[z,ac]])
def earlyNo : Instance := (cd,normal ++ [[z,ab]])
def emptyChoice : Instance := (z,[[]])

def positive : Instance := (cd,normal ++ [[z,acd]])
def negative : Instance := (cd,normal ++ [[z,ade]])

theorem bounds_replay :
    lower earlyYes = d ∧ upper earlyYes = acd ∧
      lower earlyNo = cd ∧ upper earlyNo = [true,true,true,true,false] ∧
      lower positive = z ∧ upper positive = acd ∧
      lower negative = c ∧ upper negative = acde := by
  decide +kernel

theorem early_replay :
    MixedMatching.attempt 1 earlyYes = none ∧ MixedMatching.attempt 1 earlyNo = none ∧
      shortcut earlyYes = some true ∧ shortcut earlyNo = some false ∧
        shortcut emptyChoice = some false := by
  decide +kernel

theorem relative_replay :
    MatchingAbsorb.absorbed (5,normal) = [] ∧
      shortcut positive = none ∧ shortcut negative = none ∧
      omitted positive = [1,4] ∧ omitted negative = [1] ∧
      erasable (5,normal) (omitted positive) = [0] ∧ erasable (5,normal) (omitted negative) = [0] ∧
      (prepare positive).2 = [z,cd] :: normal ∧
      attempt positive = some true ∧ attempt negative = some false := by
  decide +kernel

#eval (lower earlyYes,upper earlyYes,shortcut earlyYes,lower earlyNo,upper earlyNo,shortcut earlyNo)
#eval (MatchingAbsorb.absorbed (5,normal),
  erasable (5,normal) (omitted positive),erasable (5,normal) (omitted negative),
  attempt positive,attempt negative)

end BooleanWitnessAlgebra.Conditional.Syndrome.DemandEnvelope.Replay
