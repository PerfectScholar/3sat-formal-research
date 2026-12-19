import ResidualColourPairSharedParity
import ResidualColourPairLearnedSignControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.LearnedSign.SharedParity.Controls

open Erase (inspect erase)
open Realize (node)
open LearnedSign.Controls (cyclePattern parityGraph)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxHeartbeats 8000000
set_option maxRecDepth 15000

theorem cycle_cache_profile :
    let p := cyclePattern true
    let o := build (binary p)
    (requests p o).length = 21 ∧ (cache p (keys (requests p o))).length = 3 := by decide +kernel

theorem same_side_reuses_key :
    let p := cyclePattern true
    let o := build (binary p)
    key p o (node 0,node 2) = key p o (node 0,node 4) ∧
      key p o (node 0,node 2) ≠ key p o (node 0,node 1) := by decide +kernel

theorem inconsistent_and_empty_queries :
    let p := inspect (parityGraph,0)
    let edge : Edge := (node 0,node 1)
    let bad := build (parityCNF p (erase p).1)
    let empty := build (parityCNF p [])
    query bad edge false = true ∧ query bad edge true = true ∧
      query empty edge false = false ∧ query empty edge true = false := by decide +kernel

theorem cached_cycle_quotient :
    let p := cyclePattern true
    let b := learned p
    ((erase p).1.filter (SignedDominance.retained b)).length = 2 := by
  dsimp only
  rw [learned_eq]
  exact LearnedSign.Controls.shared_cycle_quotient.1

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.LearnedSign.SharedParity.Controls
