import ResidualChainResourceTicketCoveredProjection

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.CoveredProjection.Controls

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock

set_option maxHeartbeats 810000

private def common : CNF Nat :=
  [[(1,true),(2,false),(3,true)],[(0,true),(1,true),(3,false)],[(0,false),(1,false),(3,false)],
    [(0,false),(1,false),(3,true)],[(0,true),(1,false),(3,true)],[(0,true),(1,true),(3,true)],
    [(0,true),(1,true),(2,true)],[(0,false),(1,true),(3,false)],[(0,true),(1,false),(3,false)]]

def input (extra : Bool) : CNF Nat :=
  if extra then [(0,false),(1,true),(3,true)] :: common else common

private theorem no_silent (b : Bool) : SilentPivot.candidates (input b) = [] := by
  cases b <;> decide +kernel

theorem opposite_rows_stall (b : Bool) : terminal 3 (SilentPivot.closure (input b)) = none := by
  have fixed : SilentPivot.step (input b) = input b := (SilentPivot.step_eq_iff _).mpr (no_silent b)
  have original : SilentPivot.closure (input b) = input b := Function.iterate_fixed fixed _
  have over : 3 < (input b).distinctVars.length := by cases b <;> decide +kernel
  let row : Clause Nat := [(0,false),(1,false),(3,false)]
  have first : row ∈ input b := by cases b <;> decide +kernel
  have second : row.map Barrier.flip ∈ input b := by cases b <;> decide +kernel
  have nonHorn := Barrier.opposite_triples_block_horn (by simp [row]) first second
  have absent : Orientation.decideHorn (input b) = none := by
    cases h : Orientation.decideHorn (input b) with
    | none => rfl
    | some value => exact (nonHorn ((Orientation.decideHorn_spec _ value).mp h).1).elim
  rw [original]
  simp [terminal,Nat.not_le_of_gt over,absent]

theorem only_covered_name (b : Bool) : CoveredPivot.candidates (input b) = [2] := by
  cases b <;> decide +kernel

private theorem one_round (b : Bool) : CoveredPivot.closure (input b) = CoveredPivot.step (input b) := by
  have run : CoveredPivot.Run (input b) (CoveredPivot.step (input b)) := CoveredPivot.rounds_run _ 1
  have stable : CoveredPivot.candidates (CoveredPivot.step (input b)) = [] := by cases b <;> decide +kernel
  exact (CoveredPivot.stable_terminal_unique run stable).symm

theorem covered_finishes_opposite :
    terminal 3 (CoveredPivot.closure (input false)) = some true ∧
    terminal 3 (CoveredPivot.closure (input true)) = some false := by
  rw [one_round false,one_round true]
  decide +kernel

private def bare : CNF Nat := [[(0,true),(1,true)],[(0,false),(1,true)]]

theorem arbitrary_row_deletion_can_lose_cover :
    CoveredPivot.safe ([(1,true)] :: bare) 0 = true ∧ CoveredPivot.safe bare 0 = false := by
  decide +kernel

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.CoveredProjection.Controls
