import ResidualCyclicWindowRelativeBinarySeparatorRankTripleSubbatch

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleSubbatch.Control

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TernaryMixedRelation (Point mode)
open TripleBatch (Ports)

set_option maxRecDepth 42000
set_option maxHeartbeats 12000000

def arm (u : Nat) (excluded : Point) : State :=
  ([⟨[0,u,u+1],!excluded.1⟩], [[(u,false),(1,!excluded.2.1)],[(u+1,false),(2,!excluded.2.2)]])

def fixture (adjacent : Bool) : State :=
  let middle : Point := if adjacent then (false,false,true) else (false,true,true)
  let branches := [arm 3 (false,false,false),arm 5 middle,arm 7 (true,true,false)]
  (branches.flatMap Prod.fst,[[(0,false),(1,true)],[(2,true),(2,false)]] ++ branches.flatMap Prod.snd)

theorem fixture_satisfiable (adjacent : Bool) : Satisfiable (fixture adjacent) := by
  let a (v : Nat) : Bool := ([0,1,2,8] : List Nat).contains v
  cases adjacent
  · exact ⟨a,by simp [fixture,arm,AffineSystem.Holds,AffineEquation.Holds,a]; decide +kernel,by decide +kernel⟩
  · exact ⟨a,by simp [fixture,arm,AffineSystem.Holds,AffineEquation.Holds,a]; decide +kernel,by decide +kernel⟩

#eval ([true,false] : List Bool).map fun adjacent =>
  let s := fixture adjacent
  let p : Ports := (0,1,2)
  let rs := TripleBatch.reports 2 (s,p)
  let selected := best p rs
  (adjacent, rs.map (·.2.2), mode (TripleBatch.Encoding.admitted (TripleBatch.joined rs)),
    (TripleBatch.prepare 2 (s,p)).isNone, score selected,
    selected.map fun out => (out.1.map Prod.fst,out.2.2,(TripleBatch.replace s out).1.length))

#eval let s := fixture true
  let t := JointSaturation.run 2 s
  ((JointSaturation.next 2 s s).isNone,t.1.length,TripleBatch.tryTriples 2 t,tryTriples 2 t)

#print axioms fixture_satisfiable

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleSubbatch.Control
