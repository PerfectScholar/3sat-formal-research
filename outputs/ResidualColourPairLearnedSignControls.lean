import ResidualColourPairLearnedQuotient

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.LearnedSign.Controls

open Erase (inspect erase)
open Realize (node)
open SignedTwin (readBoundary equality)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

def cycleEdges : List Edge := [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5)]

def cycle (closed : Bool) : Graph :=
  Realize.make (List.range 6,cycleEdges)
    (if closed then cycleEdges else [(1,2),(2,3),(4,5),(0,5)])

def cyclePattern (closed : Bool) : Erase.Pattern := inspect (cycle closed,0)

theorem purely_structural_abstains : SignedDominance.attempt (cycle true,0) = none := by decide +kernel

theorem shared_cycle_quotient :
    let p := cyclePattern true
    let b := learned p
    ((erase p).1.filter (SignedDominance.retained b)).length = 2 ∧
      SignedDominance.rep b (node 0) = SignedDominance.rep b (node 2) ∧
      SignedDominance.rep b (node 0) = SignedDominance.rep b (node 4) := by decide +kernel

theorem cycle_cut_controls_fact :
    let a := cyclePattern true
    let b := cyclePattern false
    erase a = erase b ∧
      (flags a (build (binary a)) (node 0,node 3)).1 = true ∧
      (flags b (build (binary b)) (node 0,node 3)).1 = false := by decide +kernel

def parityGraph : Graph :=
  Realize.make ([0,1,2,3,4],[(0,1),(0,2),(1,2),(0,3),(0,4)])
    [(0,1),(0,2),(1,3),(3,4)]

theorem parity_derives_relations :
    let p := inspect (parityGraph,0)
    let o := build (binary p)
    let equalPair : Edge := (node 1,node 4)
    let oddPair : Edge := (node 2,node 4)
    adjacent (equality (readBoundary p)) equalPair.1 equalPair.2 = false ∧
    adjacent (erase p) oddPair.1 oddPair.2 = false ∧
    noNonmembers o equalPair = false ∧
    noNonmembers o oddPair = false ∧
    (flags p o equalPair).2 = true ∧
    (flags p o oddPair).1 = true := by decide +kernel

theorem cycle_decided :
    answerGraph (cycle true) = some true := by decide +kernel

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.LearnedSign.Controls
