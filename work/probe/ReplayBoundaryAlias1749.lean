import ModThreeResidueBoundaryAliasSolve

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias.Replay

open Cslib.Logic.PL

set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

def chain : List Cell :=
  [⟨0,1,2,1⟩,⟨2,0,1,2⟩,⟨2,3,4,1⟩,⟨4,2,3,2⟩,⟨0,4,5,1⟩]

def chainClash : List Cell := chain ++ [⟨0,2,4,0⟩]

theorem chain_exposes_binary :
    root (frame chain,0) = root (frame chain,4) ∧
    residual chain = [[(0,true),(5,false)]] ∧ solve chain = some true := by
  decide +kernel

theorem chain_exposes_empty :
    residual chainClash = [[(0,true),(5,false)],[]] ∧
    solve chainClash = some false := by
  decide +kernel

def laterPair : List Cell := [⟨0,1,2,1⟩,⟨2,0,1,2⟩,⟨1,3,4,1⟩,⟨2,4,3,2⟩]

def laterClash : List Cell := laterPair ++ [⟨0,3,4,0⟩]

theorem later_pair_only_visible_after_contraction :
    matched (readCell laterPair 2) (readCell laterPair 3) = false ∧
    matched (readCell (normalize laterPair) 2) (readCell (normalize laterPair) 3) = true := by
  decide +kernel

theorem second_round_sat :
    solve laterPair = none ∧ residual (normalize laterPair) = [] ∧
    solve (normalize laterPair) = some true := by
  decide +kernel

theorem second_round_refutes :
    solve laterClash = none ∧ residual (normalize laterClash) = [[]] ∧
    solve (normalize laterClash) = some false := by
  decide +kernel

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias.Replay
