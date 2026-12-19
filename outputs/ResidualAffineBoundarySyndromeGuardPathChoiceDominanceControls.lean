import ResidualAffineBoundarySyndromeGuardPathChoiceDominanceNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceDominance.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)

set_option maxHeartbeats 2300000
set_option maxRecDepth 12500

def wide : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)],
   [(6,true),(7,true),(8,true)],[(9,true),(10,true),(11,true)]]

def binary (sign : Bool) : CNF Nat :=
  [[(0,false),(3,false)],[(1,false),(4,false)],[(2,false),(5,false)],
   [(0,false),(7,false)],[(1,false),(6,false)],[(2,false),(9,sign)],[(8,false),(9,false)]]

def raw (sign : Bool) : CNF Nat := binary sign ++ wide

theorem initial_trigger :
    candidate (build (binary false)) wide [(6,true),(7,true),(8,true)] = none ∧
    deletion (build (binary false)) wide = some ([(9,true),(10,true),(11,true)],(9,true)) := by
  decide +kernel

theorem next_trigger :
    ((step (build (binary false)) wide).bind fun f => candidate (build (binary false)) f
      [(6,true),(7,true),(8,true)]) = some (6,true) := by
  decide +kernel

theorem previous_declines :
    ChoiceComponents.run 2 (build (binary false)) wide = none ∧
    ChoiceComponents.run 2 (build (binary true)) wide = none := by
  decide +kernel

private def sizes (o : Oracle) (f : CNF Nat) :=
  (ChoiceComponents.plan o (ChoiceComponents.domains o f)).map List.length

theorem fixed_components :
    sizes (build (binary false)) (close (build (binary false)) wide) = [2,1,1] ∧
    sizes (build (binary true)) (close (build (binary true)) wide) = [3,1] := by
  decide +kernel

theorem raw_gate :
    attempt 2 (raw false) = some true ∧ attempt 2 (raw true) = none ∧ attempt 3 (raw true) = some true := by
  decide +kernel

theorem raw_solves_before_fallback (width localCap fallback : Nat) :
    solveCNF width localCap 2 fallback (raw false) = some true := by
  simp only [solveCNF,raw_gate.1,Option.orElse_some]

theorem equivalent_alternatives_keep_one :
    close (build []) [[(0,true),(1,true),(2,true)]] = [[(2,true)]] := by
  decide +kernel

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceDominance.Controls
