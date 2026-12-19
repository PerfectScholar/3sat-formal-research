import ResidualCyclicWindowRelativeBinaryDeferredEntry
import ResidualScopeConsistencyExamples

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.Deferred

open Cslib.Logic.PL Cslib.Complexity
open ScopeConsistency (parityRows Tables)
open ScopeAffineSamples (visible)
open RelativeBinary (Plan check prepare support labels)

set_option maxHeartbeats 12000000
set_option maxRecDepth 33000

def piece (x y z : Nat) : CNF Nat :=
  [[(x,true),(y,true),(z,true)]] ++ parityRows x y z false

def corner : CNF Nat := piece 0 1 2 ++ piece 0 3 4 ++ [[(1,false),(1,true)],[(2,false),(2,true)]]

def triangle : CNF Nat := piece 0 1 2 ++ piece 0 3 4 ++ piece 1 3 5

private def explicitGuide : XORSAT.System :=
  [⟨[visible 0,visible 1,visible 2],false⟩,⟨[visible 0,visible 3,visible 4],false⟩,
    ⟨[visible 1,visible 3,visible 5],false⟩]

theorem corner_satisfiable : corner.Satisfiable :=
  ⟨fun v => ([1,2,3,4] : List Nat).contains v,by decide +kernel⟩

theorem triangle_satisfiable : triangle.Satisfiable :=
  ⟨fun v => ([0,1,3] : List Nat).contains v,by decide +kernel⟩

theorem triangle_order_limit :
    let g := explicitGuide
    let ts := ScopeConsistency.tables triangle
    let p := prepare g ts
    check p [0,1,2,3,4,5] = true ∧ choose g p [0,1,2,3,4,5] = none ∧
      check p [0,1,3] = true ∧ answerAt g p [0,1,3] = some true := by
  dsimp only
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor <;> decide +kernel

#eval let ts := ScopeConsistency.tables corner
  let closed := ProjectedAffine.close ts
  let g := ProjectedAffine.guide closed
  let p := prepare g closed
  let init := labels closed
  (init,check p init,support p init,defer p init 0,RelativeBinary.finish closed,finish closed)

#eval let ts := ScopeConsistency.tables triangle
  let g := explicitGuide
  let p := prepare g ts
  let init := [0,1,2,3,4,5]
  (init,support p init,(dropped init (support p init)).map (fun v => (v,defer p init v,answerAt g p (defer p init v))),
    choose g p init,answerAt g p [0,1,3])

#print axioms corner_satisfiable
#print axioms triangle_satisfiable
#print axioms triangle_order_limit

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.Deferred
