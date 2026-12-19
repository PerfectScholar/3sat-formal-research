import ResidualWidePairMatchingFrameEntry
import ResidualWidePairIndexedStallPairs

namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame.Replay

open Cslib.Logic.PL
open IndexedProbing.Closure.Fano (full punctured portfolio_rejects_full)

set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

theorem full_stalls_structurally : IndexedProbing.Closure.finish full = (true,none,full) :=
  (stallsAtInput_exact ((geometryCheck_exact full).mp (by decide +kernel))).mp (by decide +kernel)

theorem punctured_stalls_structurally : IndexedProbing.Closure.finish punctured = (true,none,punctured) :=
  (stallsAtInput_exact ((geometryCheck_exact punctured).mp (by decide +kernel))).mp (by decide +kernel)

theorem full_rejected_by_new_entry (k cap : Nat) : MatchingFrame.decideCNF k cap full = some false :=
  (decideCNF_agrees k cap full).trans (portfolio_rejects_full k cap)

def crossed : CNF Nat := [[(0,true),(1,true)],[(0,true),(1,false),(2,true)],[(0,false),(2,false),(3,true)]]

theorem crossed_loses_seed_edge :
    ((0,false),(2,false)) ∈ (prepare crossed).2.2 ∧
      ((0,false),(2,false)) ∉ step (prepare crossed).2.1 (prepare crossed).2.2 := by
  decide +kernel

def twoRows : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)]]

def verify : IO Unit := do
  let results := [full,punctured,twoRows].map fun f => (geometryCheck f,stallsAtInput f)
  if results != [(true,true),(true,true),(true,false)] then
    throw (IO.userError s!"Unexpected geometry results: {repr results}")
  if MatchingFrame.decideCNF 0 0 twoRows != some true then
    throw (IO.userError "The nonstalling control did not retain its SAT answer")
  IO.println s!"Geometry and stall guards, full, punctured and nonstalling: {repr results}"
  IO.println "The nonstalling source retains SAT. The Fano stalls are verified without invoking either capacity entry."

#eval verify

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame.Replay

