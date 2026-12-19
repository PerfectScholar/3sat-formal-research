import ResidualNonGrowingPivotModeInterfaceGlue

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.Replay

open Cslib.Logic.PL

set_option maxHeartbeats 4700000
set_option maxRecDepth 14000

def positive (x y : Nat) : TwoShared.Pair := ((x,true),(y,true))

def cycle : Bank :=
  [(positive 0 1,positive 2 3),(positive 2 3,positive 4 5),(positive 4 5,positive 0 1)]

def star : Bank :=
  [(positive 8 9,positive 20 21),(positive 9 10,positive 20 21),(positive 8 10,positive 20 21)]

def independent : Bank := cycle ++ star

def shared (sign : Bool) : Bank :=
  independent ++ [(positive 0 6,positive 20 21),(((1,sign),(7,true)),positive 20 21)]

def exposedThree : Bank :=
  shared false ++ [(positive 2 13,positive 20 21)]

def widths (b : Bank) : List Nat := (interfaces b).map fun p => p.2.length

#eval (widths independent,widths (shared true),widths (shared false),widths exposedThree)
#eval (PairModes.solve independent,solve independent,
  PairModes.solve (shared true),solve (shared true),PairModes.solve (shared false),solve (shared false))
#eval (attemptCNF (encode (shared true)),attemptCNF (encode (shared false)))

theorem old_mixed_now_decides :
    PairModes.solve independent = none ∧ widths independent = [0,0] ∧ solve independent = some true := by
  decide +kernel

theorem two_ports_incompatible :
    PairModes.solve (shared true) = none ∧ widths (shared true) = [2,2] ∧
      solve (shared true) = some false := by
  decide +kernel

theorem two_ports_compatible :
    PairModes.solve (shared false) = none ∧ widths (shared false) = [2,2] ∧
      solve (shared false) = some true := by
  decide +kernel

theorem raw_both_verdicts :
    attemptCNF (encode (shared true)) = some false ∧
      attemptCNF (encode (shared false)) = some true := by
  decide +kernel

theorem wide_declines :
    narrow (interfaces exposedThree) = false ∧ solve exposedThree = none := by
  decide +kernel

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.Replay
