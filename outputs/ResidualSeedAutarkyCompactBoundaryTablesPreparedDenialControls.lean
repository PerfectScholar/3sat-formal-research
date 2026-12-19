import ResidualSeedAutarkyCompactBoundaryTablesPreparedDenial
import ResidualSeedAutarkyCompactBoundaryTablesQuartetParityControls

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.PreparedDenial.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Satisfiable)
open Tables.ParityChain.Controls (dense)
open AffinePreparedDenialTerminal (catalog demands pieces packed ready)

set_option maxRecDepth 21500

def mixed : AffineAbsorption.State :=
  let ts := Closure.pack dense.2
  (QuartetParity.learn dense.2 ++ CoverEliminate.AffineFrame.frame ts,
    QuartetParity.Controls.corrections ([],dense.2))

def demandCuts : List XORSAT.System :=
  demands (catalog (AffineSharedElimination.Update.prepare mixed.1)) mixed.2

def wide : XORSAT.System := [⟨[0,1,2,3],false⟩,⟨[7,8],true⟩]

def pinnedWide : CNF Nat :=
  [[(0,false)],[(1,false)],[(2,false)],[(3,false)],[(7,true)]]

def clash : CNF Nat := pinnedWide ++ [[(8,true)]]

def wideCuts (f : CNF Nat) := demands (catalog (AffineSharedElimination.Update.prepare wide)) f

theorem pinned_wide_sat : Satisfiable (wide,pinnedWide) := by
  refine ⟨fun v => v == 7,?_⟩
  constructor
  · intro e used
    simp only [wide,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> decide +kernel
  · decide +kernel

#print axioms pinned_wide_sat

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.PreparedDenial.Controls
