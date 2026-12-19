import ResidualCyclicWindowRelativeBinarySharedSupportEntry
import ResidualCyclicWindowRelativeBinaryDeferredControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SharedSupport

open Cslib.Logic.PL Cslib.Complexity
open ScopeConsistency (parityRows)
open ScopeAffineSamples (visible)
open RelativeBinary (check prepare labels)

set_option maxHeartbeats 13000000
set_option maxRecDepth 33000

private def loopCNF : CNF Nat := Deferred.triangle ++ [[(2,false),(2,true)]]

private def guideSmall : XORSAT.System :=
  [⟨[visible 0,visible 1,visible 2],false⟩,⟨[visible 0,visible 3,visible 4],false⟩,
    ⟨[visible 1,visible 3,visible 5],false⟩]

theorem shared_triangle_recovers :
    let p := prepare guideSmall (ScopeConsistency.tables Deferred.triangle)
    let initial := [0,1,2,3,4,5]
    sharedNames p initial = [0,1,3] ∧ preferred p initial = [0,1,3] ∧
      Deferred.choose guideSmall p initial = none ∧ choose guideSmall p initial = some true := by
  dsimp only
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor <;> decide +kernel

private def wideCNF : CNF Nat :=
  parityRows 0 1 2 false ++ [[(0,true),(3,true)],[(1,true),(4,true)],[(2,true),(5,true)]]

private def wideGuide : XORSAT.System := [⟨[visible 0,visible 1,visible 2],false⟩]

private def widePlan : RelativeBinary.Plan := prepare wideGuide (ScopeConsistency.tables wideCNF)

private def wideNames : List Nat := [0,1,2,3,4,5]

theorem wide_formula_satisfiable : wideCNF.Satisfiable :=
  ⟨fun v => ([3,4,5] : List Nat).contains v,by decide +kernel⟩

theorem wide_floor_excludes_all {keep : List Nat} (within : keep ⊆ wideNames)
    (accepted : check widePlan keep = true) : Deferred.answerAt wideGuide widePlan keep = none := by
  exact impossible_answerAt (by decide +kernel) within accepted

#eval let ts := ProjectedAffine.close (ScopeConsistency.tables loopCNF)
  let g := ProjectedAffine.guide ts
  let p := prepare g ts
  let initial := labels ts
  (initial,sharedNames p initial,preferred p initial,Deferred.choose g p initial,choose g p initial)

#eval let ts := ProjectedAffine.close (ScopeConsistency.tables Deferred.corner)
  let g := ProjectedAffine.guide ts
  let p := prepare g ts
  let initial := labels ts
  (initial,sharedNames p initial,preferred p initial,Deferred.answerAt g p (preferred p initial))

#eval (check widePlan wideNames,mandatory widePlan wideNames,possible wideGuide widePlan wideNames)

#print axioms shared_triangle_recovers
#print axioms wide_formula_satisfiable
#print axioms wide_floor_excludes_all

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SharedSupport
