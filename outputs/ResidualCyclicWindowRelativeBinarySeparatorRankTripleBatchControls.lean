import ResidualCyclicWindowRelativeBinarySeparatorRankTripleBatch

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleBatch.Control

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TernaryMixedRelation (mode)

set_option maxRecDepth 42000
set_option maxHeartbeats 12000000

def arm (u : Nat) (positive : Bool) : State :=
  ([⟨[0,u,u+1],true⟩], [[(u,false),(1,true)],[(u+1,false),(2,positive)]])

def fixture (opposite : Bool) : State :=
  let branches := [arm 3 true,arm 5 (!opposite),arm 7 true]
  (branches.flatMap Prod.fst,[[(0,false),(1,true)],[(2,true),(2,false)]] ++ branches.flatMap Prod.snd)

theorem fixture_satisfiable (opposite : Bool) : Satisfiable (fixture opposite) := by
  let a (v : Nat) : Bool := v == 0 || v == 1
  cases opposite
  · exact ⟨a,by simp [fixture,arm,AffineSystem.Holds,AffineEquation.Holds,a]; decide +kernel,by decide +kernel⟩
  · exact ⟨a,by simp [fixture,arm,AffineSystem.Holds,AffineEquation.Holds,a]; decide +kernel,by decide +kernel⟩

private def excluding (excluded : List TernaryMixedRelation.Point) : TernaryMixedRelation.Table :=
  TernaryMixedRelation.points.filter fun b => !(excluded.contains b)

theorem adjacent_missing_modes :
    mode (excluding [(false,false,false)]) = none ∧
    mode (excluding [(false,false,true)]) = none ∧
    mode (excluding [(false,false,false),(false,false,true)]) = some none := by
  decide +kernel

#eval ([true,false] : List Bool).map fun opposite =>
  let s := fixture opposite
  let ports : Ports := (0,1,2)
  let gs := reports 2 (s,ports)
  (opposite,gs.map (fun g => (g.1,g.2.2,mode g.2.1)),mode (Encoding.admitted (joined gs)),
    (prepare 2 (s,ports)).map (fun out => ((replace s out).1.length,out.2.2)))

#eval let s := fixture true
  let t := JointSaturation.run 2 s
  ((JointSaturation.next 2 s s).isNone,t.1.length,
    ComponentRank.solveParts 2 t (AffineFrameConsequences.hull t.2),tryTriples 2 t)

#print axioms fixture_satisfiable
#print axioms adjacent_missing_modes

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleBatch.Control
