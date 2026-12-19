import ResidualCyclicWindowRelativeBinarySeparatorRankPairContraction

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.PairContraction.Control

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (bits)
open BinaryTorsoPath.TwoCut (Bits)

set_option maxHeartbeats 9500000
set_option maxRecDepth 44000

def arm (atName : Nat) (forbidden : Bits) : State :=
  ([⟨[0,atName,atName+1],forbidden.1⟩,⟨[1,atName+2,atName+3],forbidden.2⟩],
    [[(atName,true),(atName+1,true)],[(atName+2,true),(atName+3,true)],
      [(atName,false),(atName+2,false)]])

def input (forbidden : List Bits) : State :=
  let arms := (forbidden.zipIdx).map fun (b,i) => arm (4*i+2) b
  (arms.flatMap Prod.fst,[[(0,true),(1,true)]] ++ arms.flatMap Prod.snd)

def compatible : State := input [(false,false),(true,true)]

def incompatible : State := input bits

theorem compatible_satisfiable : Satisfiable compatible := by
  let a (v : Nat) := ([0,3,4,5,6,7,9] : List Nat).contains v
  refine ⟨a,?_,by decide +kernel⟩
  simp [compatible,input,arm,AffineSystem.Holds,AffineEquation.Holds,a]
  decide +kernel

#eval let u := Saturation.run 2 compatible
  let q := (u,(0,1))
  let gs := selected 2 q
  (u.1.length, (Saturation.pick 2 compatible compatible).isNone,
    ComponentRank.solveParts 2 u (AffineFrameConsequences.hull u.2),
    gs.map Prod.fst, message q.2 gs, tryPairs 2 u)

#eval let q := (incompatible,(0,1))
  let gs := selected 2 q
  (gs.length,message q.2 gs,tryPins 2 q)

#print axioms compatible_satisfiable

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.PairContraction.Control
