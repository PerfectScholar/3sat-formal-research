import ResidualColourPairBankNative
import ResidualColourTerminalPaddingControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Controls

open Erase (inspect)

def disjointPairsOutside : Graph := ([5,6,7,8],[(5,6),(7,8)])

def disjointPairs : Graph :=
  (List.range 9,disjointPairsOutside.2 ++
    [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(3,5),(3,6),(4,7),(4,8)])

theorem disjoint_pair_test :
    Erase.attempt (disjointPairs,0) = none ∧
    (table (inspect (disjointPairs,0))).length = 2 ∧
    star (table (inspect (disjointPairs,0))) = false ∧
    scan disjointPairs = some disjointPairsOutside := by decide +kernel

theorem shared_endpoint_test :
    star [(0,1),(0,2),(0,3)] = true ∧
    neutral [(0,1),(0,2),(0,3)] = true ∧
    neutral [(0,1),(2,3),(4,5)] = false := by decide +kernel

theorem two_links_refused :
    shape (inspect (TerminalPadding.Controls.twoLinks,0)) = true ∧
    (table (inspect (TerminalPadding.Controls.twoLinks,0))).length = 3 ∧
    attempt (TerminalPadding.Controls.twoLinks,0) = none := by decide +kernel

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Controls
