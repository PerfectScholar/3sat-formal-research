import ModThreeResidueCoordinateSum
import ReplayPairContract1733

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.CoordinateSum.Replay

open Cslib.Logic.PL
open CoordinateMasks (active coordinates)
open Signatures (trace prepare)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase

set_option maxHeartbeats 6300000
set_option maxRecDepth 24000

def pinnedFork : CNF Nat :=
  [(0,1,2),(1,3,4),(2,5,6),(7,3,8),(7,3,9),(7,8,9)].map
    fun (x,y,z) => [(x,true),(y,true),(z,true)]

private def forms (f : CNF Nat) : System :=
  let q := Packet.board f
  coordinates q.width (trace q.width q.rows)

private def oracle (f : CNF Nat) : GuardImplicationTable.Oracle :=
  GuardImplicationTable.build (Contract.core (forms f))

private def after (f : CNF Nat) : System :=
  Contract.reduce (Packet.board f).width (forms f) (oracle f)

private def words (rs : System) : List (List F) :=
  rs.map fun r => (active r.coeffs 0).map Prod.fst

private def sums (rs : System) : List F := rs.map fun r => r.coeffs.sum

theorem pinned_fork_replay :
    (prepare (Packet.board pinnedFork)).isSome = true ∧
    PairMasks.verdict (forms pinnedFork) = none ∧
    (oracle pinnedFork).1 = false ∧
    (words (forms pinnedFork)).head? = some [1,1,1,1] ∧
    (words (after pinnedFork)).head? = some [1,1,1] := by
  decide +kernel

theorem fixed_coordinate_replay :
    let t := Backbone.entries (oracle pinnedFork,List.range (Packet.board pinnedFork).width)
    Backbone.lookup (t,9) = (some false,(9,true)) ∧
    ((forms pinnedFork).head?.map fun r => (active r.coeffs 0,r.rhs)) =
      some ([(1,2),(1,4),(1,5),(1,9)],1) ∧
    ((after pinnedFork).head?.map fun r => (active r.coeffs 0,r.rhs)) =
      some ([(1,2),(1,4),(1,5)],1) := by
  decide +kernel

theorem pinned_fork_extra_constraint :
    let rs := after pinnedFork
    let a := seed (Packet.board pinnedFork).width (fun i => i == 4 || i == 5)
    (rs.head?.map fun r => value r a == 2) = some false ∧
      rs.any (fun r => value r a == 2) = true := by
  decide +kernel

theorem pinned_fork_satisfiable : pinnedFork.OneSatisfiable := by
  exact ⟨fun i => i == 0 || i == 4 || i == 5 || i == 7,by decide +kernel⟩

#eval [pinnedFork,Contract.Replay.fixedCase,Contract.Replay.aliasCase,
    Contract.Replay.escapeCase].map fun f => (sums (forms f),sums (after f),words (after f))
#eval (forms pinnedFork).head?.map fun r => (active r.coeffs 0,r.rhs)
#eval (after pinnedFork).head?.map fun r => (active r.coeffs 0,r.rhs)
#eval Backbone.entries (oracle pinnedFork,List.range (Packet.board pinnedFork).width)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.CoordinateSum.Replay
