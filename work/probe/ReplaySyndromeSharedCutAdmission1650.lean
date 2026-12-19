import AffineConditionalSyndromeSharedCutAdmissionNative
import ReplaySyndromeSharedCut1649

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut.AdmissionReplay

open Replay (disjoint positive negative twoShared x y)

set_option maxHeartbeats 3300000
set_option maxRecDepth 13500

def anchored : Cut :=
  ([true,true,true],[[x,[true,true,false]]],[[y,[true,false,true]]])

def outside : Cut := ([true,true,true],disjoint.2.1,disjoint.2.2)

private def stats (k : Nat) (q : Cut) :=
  let norm := normalize q
  (inSpan (norm.2.1 ++ norm.2.2).flatten norm.1,overlap norm,
    (propose norm).2.length,validate norm (propose norm),attemptRankFirst k q)

theorem affine_anchor_control :
    (normalize anchored).1 = [true,false,false] ∧
      overlap (normalize anchored) = 1 ∧ attemptRankFirst 1 anchored = some true := by
  decide +kernel

theorem rejection_controls :
    attemptRankFirst 1 twoShared = none ∧
      attemptRankFirst 2 twoShared = some true ∧
      attemptRankFirst 0 outside = some false ∧
      attemptRankFirst 1 negative = some false := by
  decide +kernel

theorem scans_replay :
    scanRankFirst 1 (positive.1,positive.2.1 ++ positive.2.2) = some true ∧
      scanRankFirst 1 (negative.1,negative.2.1 ++ negative.2.2) = some false := by
  decide +kernel

#eval stats 0 disjoint
#eval stats 1 positive
#eval stats 1 negative
#eval stats 1 twoShared
#eval stats 2 twoShared
#eval stats 1 anchored
#eval stats 0 outside

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut.AdmissionReplay

