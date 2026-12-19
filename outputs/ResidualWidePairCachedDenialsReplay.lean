import ResidualWidePairCachedDenials
import ResidualWidePairCapacityColourReplay
import ResidualWidePairSupportReplay

namespace CanonicalResidual.WidePairSupport.CachedDenials.Replay

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences
  (candidates)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame (raw)
open CanonicalResidual.WidePairSupport.Capacity.ColourImages.Replay (path wheel)

def pathFormula : CNF Nat := raw path
def wheelFormula : CNF Nat := raw wheel

def probes (f : CNF Nat) : Nat × Nat × Nat :=
  ((candidates f).length,(keys f).length,(liveKeys f).length)

private def binaryTest : CNF Nat := [[(0,false),(1,true)]]

private def mixedOrder : Clause Nat := [(0,true),(0,false)]

theorem same_variable_control : key mixedOrder = [(0,true)] := by decide +kernel

theorem opposite_not_shortcut : WidePairSupport.learns binaryTest mixedOrder = false := by decide +kernel

theorem binary_shortcut_control :
    [(0,false),(1,true)] ∈ hits binaryTest ∧ [(0,false),(1,true)] ∉ liveKeys binaryTest := by decide +kernel

def replay : IO Unit := do
  let sparse := probes pathFormula
  let dense := probes wheelFormula
  if sparse != (343,163,157) || dense != (1333,649,619) then
    throw (IO.userError s!"Probe counts differ: {repr sparse} {repr dense}")
  if learned binaryTest != WidePairSupport.learned binaryTest then
    throw (IO.userError "Binary-only catalogue changed")
  let pathLearned := learned pathFormula
  if pathLearned != WidePairSupport.learned pathFormula then
    throw (IO.userError "The path catalogue changed")
  IO.println s!"Path: original slots, unique keys, residual probes {repr sparse}"
  IO.println s!"Wheel: original slots, unique keys, residual probes {repr dense}"
  let openWheel := Capacity.inspect wheelFormula
  let start ← IO.monoMsNow
  let reply := decideCNF 0 0 wheelFormula
  let elapsed := (← IO.monoMsNow) - start
  if openWheel != none || reply != some false then
    throw (IO.userError s!"Wheel: direct {repr openWheel}, full {repr reply}")
  IO.println s!"Wheel: direct none, full some false in {elapsed} ms"

#eval replay

end CanonicalResidual.WidePairSupport.CachedDenials.Replay
