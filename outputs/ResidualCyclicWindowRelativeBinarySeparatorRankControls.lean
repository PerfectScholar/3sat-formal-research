import ResidualCyclicWindowRelativeBinarySeparatorRankEntry

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open FrameClosure (closedState)
open AffineFrameConsequences (hull)
open BinaryTorsoPath.Articulation (regions)
open BinaryTorsoPath.Articulation.Contraction (removed)

set_option maxRecDepth 47000
set_option maxHeartbeats 16000000

def linked (compatible : Bool) : AffineAbsorption.State :=
  ([⟨[0,1,2],true⟩,⟨[0,3,4],true⟩,⟨[0,5,6],true⟩],
    [[(0,true),(1,false)],[(0,true),(2,false)]] ++
      (if compatible then [[(0,true),(3,false)],[(0,true),(4,false)]]
       else [[(0,false),(3,false)],[(0,false),(4,true)]]) ++
      [[(0,true),(5,false)],[(0,true),(6,false)]])

def partlyDecidable : AffineAbsorption.State :=
  ([⟨[0,1,2],true⟩,⟨[0,2,3],true⟩,⟨[0,4,5],true⟩],
    ([0,1,2,3,4,5] : List Nat).map fun v => [(v,false),(v,true)])

theorem linked_satisfiable : Satisfiable (linked true) := by
  let a (v : Nat) : Bool := v == 0
  refine ⟨a,?_,by decide +kernel⟩
  simp [linked,AffineSystem.Holds,AffineEquation.Holds,a]
  decide +kernel

theorem partlyDecidable_satisfiable : Satisfiable partlyDecidable := by
  let a (v : Nat) : Bool := v == 0
  refine ⟨a,?_,by decide +kernel⟩
  simp [partlyDecidable,AffineSystem.Holds,AffineEquation.Holds,a]
  decide +kernel

#eval ([true,false] : List Bool).map fun bit =>
  let s := linked bit
  let after := closedState s
  let facts := hull after.2
  let prepared := ComponentRank.enriched after facts
  let atGate := selected 2 (prepared,0)
  let reduced := sweep 2 prepared
  (bit,regions (regionQuery (prepared,0)),atGate.map Prod.snd,
    ComponentRank.decideGiven 2 after facts, (reduced.1.length,reduced.2.length),
    ComponentRank.solveParts 2 reduced (hull reduced.2))

#eval let checked := selected 1 (partlyDecidable,0)
  (checked,removed checked,(contract 1 (partlyDecidable,0)).1.length)

#print axioms linked_satisfiable
#print axioms partlyDecidable_satisfiable

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank
