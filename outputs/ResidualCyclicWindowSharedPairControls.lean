
import ResidualCyclicWindowSharedPairProjectionNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.SharedPairTables

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open DegreeTwoBatch (settle)
open ProjectionWidth.RelativeBorder (hull)
open PairProjection.ThreeBoundary (uncovered)

set_option maxHeartbeats 5000000

private def block (w v : Nat) (sign : Bool) : Formula :=
  [[(0,false),(v,true)],[(0,true),(v,false)],[(v,true),(1,!sign)],
    [(v,false),(1,sign),(w,true)]]

private def copies (w base : Nat) (sign : Bool) : Formula :=
  [base,base+1,base+2].flatMap fun v => block w v sign

def sample : Formula := copies 2 5 true ++ copies 3 8 false ++ copies 4 11 true

def oneSign : Formula := copies 2 5 true ++ copies 3 8 true ++ copies 4 11 true

def samplePinned : Formula := sample ++ [[(0,false)]]

private def junction : Ends := (0,1)

theorem three_wings_join :
    settle sample = sample ∧
      (sourceBank sample junction).length = 3 ∧ (victims sample junction).length = 9 ∧
      ((sourceBank sample junction).all fun t => !(uncovered (border junction t.1) t.2).isEmpty) = true ∧
      livePairs (sourceBank sample junction) = [(true,false),(true,true)] ∧
      check junction (sourceBank sample junction) = true := by decide +kernel

private def alone : Formula :=
  (sourceBank sample junction).flatMap (fun t => hull (border junction t.1) t.2)

theorem separate_hulls_lose_information :
    alone.eval (fun v => v == 0) = true ∧
      (emit junction (sourceBank sample junction)).eval (fun v => v == 0) = false := by decide +kernel

theorem same_sign_declines :
    check junction (sourceBank oneSign junction) = false ∧ next oneSign = none := by decide +kernel

theorem sample_new_route :
    DegreeThreeGroup.next sample = none ∧ (offer sample junction).isSome = true := by decide +kernel

#eval (DegreeThreeGroup.solve sample,solve sample,DegreeThreeGroup.solve samplePinned,solve samplePinned)
#eval (DegreeThreeGroup.groupFirst 0 (presentCopies sample),sharedFirst 0 (presentCopies sample),
  DegreeThreeGroup.groupFirst 0 (presentCopies samplePinned),sharedFirst 0 (presentCopies samplePinned))

#print axioms three_wings_join
#print axioms separate_hulls_lose_information
#print axioms same_sign_declines
#print axioms sample_new_route

end CanonicalResidual.SettledCutBarriers.CyclicWindow.SharedPairTables
