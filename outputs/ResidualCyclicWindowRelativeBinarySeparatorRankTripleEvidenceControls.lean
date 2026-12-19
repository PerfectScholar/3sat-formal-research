import ResidualCyclicWindowRelativeBinarySeparatorRankTripleEvidenceContraction

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleEvidence.Control

open Cslib.Logic.PL
open AffineAbsorption (State)
open TernaryMixedRelation (Point points)

set_option maxRecDepth 23000
set_option maxHeartbeats 7500000

def frame (start : Nat) (guard : Bool) : CNF Nat :=
  let a := start
  let b := start+1
  let c := start+2
  [[(a,true),(b,true)],[(b,true),(c,true)],
    [(0,guard),(a,true)],[(0,guard),(b,true)],[(0,guard),(c,true)]]

def exampleState (opposite : Bool) : State :=
  ([⟨[3,4,5],true⟩,⟨[6,7],!opposite⟩],
    [[(1,true),(1,false)],[(2,true),(2,false)]] ++ frame 3 true ++
      [[(0,false),(6,true)],[(0,false),(7,false)],[(6,true),(7,false)]])


open PhaseJoin
open AffineClauseVolume (Satisfiable)

def ports : TripleBatch.Ports := (0,1,2)

theorem examples_satisfiable (opposite : Bool) : Satisfiable (exampleState opposite) := by
  let a (i : Nat) := ([3,4,5] : List Nat).contains i || (!opposite && i == 6)
  cases opposite
  · exact ⟨a,by simp [exampleState,AffineSystem.Holds,AffineEquation.Holds,a]; decide +kernel,by decide +kernel⟩
  · exact ⟨a,by simp [exampleState,AffineSystem.Holds,AffineEquation.Holds,a]; decide +kernel,by decide +kernel⟩

def dead : State :=
  let s := exampleState true
  (s.1 ++ [⟨[9,10,11],false⟩],s.2 ++ frame 9 true)

#eval ([true,false] : List Bool).map fun gate =>
  let s := exampleState gate
  let q := (s,ports)
  let gs := TripleBatch.reports 0 q
  (gs.map (fun g => (g.1,g.2.1.length,g.2.2.length)),(live gs).length,
    TripleBatch.Encoding.complete (TripleBatch.joined gs),
    TripleSubbatch.score (TripleSubbatch.best ports gs),
    TripleLift.tryPortsShared 0 q,
    (prepare 0 q).map (fun a => (a.1.map Prod.fst,a.2.1,(candidates (TripleBatch.replace s (TripleLift.assembly a))).length)),
    tryPorts 0 q)

#eval let q := (dead,ports)
  let gs := TripleBatch.reports 0 q
  ((live gs).length,tryPorts 0 q)

#print axioms examples_satisfiable

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleEvidence.Control
