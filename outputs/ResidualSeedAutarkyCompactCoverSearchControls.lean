import ResidualSeedAutarkyCompactCoverCost
import ResidualSeedAutarkyCompactPairedControls

namespace CanonicalResidual.SeedAutarky.Compact.Paired.CoverSearch.Controls

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome
  (parts)
open Paired.Controls (joined parity)

set_option maxRecDepth 42000
set_option maxHeartbeats 22000000

def cutSize (g : CNF Nat) (cap : Nat) : Option Nat :=
  (least g (wideRows g) cap).map List.length

def tableCount (g : CNF Nat) (cap : Nat) : Option Nat :=
  (plan cap g).map List.length

theorem joined_found_automatically :
    cutSize (frame joined) 1 = none ∧ cutSize (frame joined) 2 = some 2 ∧
    tableCount (frame joined) 2 = some 9 := by
  decide +kernel

def twiceParity : CNF Nat := parity ++
  (parity.map (List.map (fun l => (l.1 + 3,l.2)))) ++ [[(2,true),(3,true)]]

theorem twiceParity_cover :
    (parts (frame twiceParity)).length = 1 ∧
    cutSize (frame twiceParity) 1 = none ∧ cutSize (frame twiceParity) 2 = some 2 ∧
    tableCount (frame twiceParity) 2 = some 9 := by
  decide +kernel

def thriceNAE : CNF Nat := joined ++
  [[(6,true),(7,true),(8,true)],[(6,false),(7,false),(8,false)],[(5,true),(6,true)]]

theorem thriceNAE_cover_boundary :
    (parts (frame thriceNAE)).length = 1 ∧
    cutSize (frame thriceNAE) 2 = none ∧ cutSize (frame thriceNAE) 3 = some 3 ∧
    tableCount (frame thriceNAE) 3 = some 27 := by
  decide +kernel

#print axioms joined_found_automatically
#print axioms twiceParity_cover
#print axioms thriceNAE_cover_boundary

end CanonicalResidual.SeedAutarky.Compact.Paired.CoverSearch.Controls
