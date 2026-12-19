import ResidualSignedChoiceHallCuts

namespace CanonicalResidual.SignedChoice.HallCuts

open Cslib.Logic.PL
open CanonicalResidual.TwoTerminal.ThreeBoundaryNeutral (table)
open CanonicalResidual.SignedChoice.FixedRows (trappedPositions)

def trapped : Query := (table,trappedPositions)

def repaired : Query := (table,[0,1,2,3,4,5,6,7,11])

theorem trapped_pair : deficient trapped [(0,false),(7,true)] = true := by decide +kernel

theorem repaired_pair : deficient repaired [(0,false),(7,true)] = false := by decide +kernel

theorem trapped_single_cut_model : (augment 1 trapped).Satisfiable := by
  let a v := (v == 6) || (v == 7) || (v == 8)
  exact ⟨a,by decide +kernel⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4500000 in
theorem trapped_pair_cut_rejects : rejects 2 trapped = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4500000 in
theorem repaired_pair_cut_model : (augment 2 repaired).Satisfiable := by
  let a v := (v == 1) || (v == 5) || (v == 6) || (v == 8)
  exact ⟨a,by decide +kernel⟩

end CanonicalResidual.SignedChoice.HallCuts
