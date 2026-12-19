import ModThreeResidueDominanceMixedNative

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed.Replay

open Cslib.Logic.PL
open ModThreeDense (F Row System)
open ModThreeDense.CoordinateMasks (active coordinates)
open ModThreeDense.Signatures (trace)

set_option maxHeartbeats 15000000
set_option maxRecDepth 25000

private def low : ModThreeDense.Input :=
  ⟨2,[⟨[1,1],1⟩]⟩

theorem two_binary_verdicts :
    ModThreeDense.MixedMasks.solve (low,[[(0,true)]]) = some true ∧
    ModThreeDense.MixedMasks.solve (low,[[(0,true)],[(1,true)]]) = some false := by
  decide +kernel

def wide : ModThreeDense.Input :=
  ⟨6,[⟨[1,0,1,1,0,0],1⟩,⟨[0,1,0,0,1,1],1⟩]⟩

def sharedClause : CNF Nat := [[(0,true),(1,true)]]

private def supports (rows : System) := rows.map (fun r => (active r.coeffs 0).length)

theorem clause_increases_support :
    supports (coordinates wide.width (trace wide.width wide.rows)) = [2,2,1,1,1,1] ∧
    supports (ModThreeDense.MixedMasks.forms wide.width (trace wide.width wide.rows) sharedClause) =
      [2,2,1,1,1,1,4] ∧
    ModThreeDense.MixedMasks.solve (wide,sharedClause) = none := by
  decide +kernel

theorem wide_satisfiable : ModThreeDense.MixedMasks.Sat (wide,sharedClause) := by
  refine ⟨fun i => i == 0 || i == 1,?_⟩
  unfold ModThreeDense.Holds
  decide +kernel

private def far : Name := .inl 1099511627776
private def near : Name := .inl 7

private def compactMixed (clash : Bool) : Dominance.Input :=
  ([([(far,1),(near,1)],1)],if clash then [[(far,true)],[(near,true)]] else [[(far,true)]])

theorem sparse_names_replay :
    (problem (compactMixed false)).1.width = 2 ∧
    solve (compactMixed false) = some true ∧ solve (compactMixed true) = some false := by
  decide +kernel

def shared : List Glue.Cell := [⟨0,1,2,0⟩,⟨1,0,3,2⟩]

#eval (solve (Dominance.compile shared),(problem (Dominance.compile shared)).1.width)
#eval supports (ModThreeDense.MixedMasks.forms wide.width (trace wide.width wide.rows) sharedClause)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed.Replay
