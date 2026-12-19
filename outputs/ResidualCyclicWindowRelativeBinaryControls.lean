import ResidualCyclicWindowRelativeBinaryEntry
import ResidualScopeConsistencyExamples

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary

open Cslib.Logic.PL
open ScopeConsistency (Tables parityRows)
open ScopeAffineSamples (visible)

set_option maxHeartbeats 15000000
set_option maxRecDepth 36000

private def equalRows (x y : Nat) : CNF Nat := [[(x,false),(y,true)],[(x,true),(y,false)]]

def joinedParity : CNF Nat :=
  parityRows 0 1 2 false ++ parityRows 8 9 10 false ++
    [[(0,true),(8,true)]] ++ equalRows 1 6 ++ equalRows 2 7

private def naive (ts : Tables) : Option Bool :=
  AffineBinaryAbsorption.solveBinary
    (ProjectedAffine.guide ts,(SameScopeTrim.BinaryClosure.scaffold ts).relabel visible)

private def selectedSupport (ts : Tables) : List Nat :=
  let done := ProjectedAffine.close ts
  support (prepare (ProjectedAffine.guide done) done) (labels done)

def aliasClause : CNF Nat := equalRows 0 1 ++ [[(0,true),(1,true),(2,true)]]

def loneClause : CNF Nat := [[(0,true),(1,true),(2,true)]]

#eval let ts := ScopeConsistency.tables joinedParity
  let done := ProjectedAffine.close ts
  (ProjectedAffine.finish (ProjectedAffine.guide done) done,naive done,selectedSupport ts,tryBoard false joinedParity)

#eval let ts := ScopeConsistency.tables aliasClause
  (labels ts,selectedSupport ts,solveTables ts)

#eval let ts := ScopeConsistency.tables loneClause
  let done := ProjectedAffine.close ts
  (check (prepare (ProjectedAffine.guide done) done) (labels done),solveTables ts)

theorem joined_satisfiable : joinedParity.Satisfiable :=
  ⟨fun v => ([0,2,7] : List Nat).contains v,by decide +kernel⟩

theorem lone_gate_declines :
    let ts := ScopeConsistency.tables loneClause
    check (prepare (ProjectedAffine.guide ts) ts) (labels ts) = false := by
  decide +kernel

#print axioms joined_satisfiable
#print axioms lone_gate_declines

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary
