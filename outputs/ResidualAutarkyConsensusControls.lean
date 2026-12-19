import ResidualAutarkyConsensusNative

namespace CanonicalResidual.SeedAutarky.Consensus

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardImplicationTable (vertices read)

set_option maxHeartbeats 1150000

def control (flip : Bool) : CNF Nat :=
  [[(0,flip),(1,false),(3,true)],[(1,true),(2,true),(3,true)],
    [(0,false),(1,true),(2,false)],[(0,false),(3,false)],[(0,true),(1,false),(2,false)]]

theorem control_same_support :
    (control false).map (List.map Prod.fst) = (control true).map (List.map Prod.fst) := rfl

theorem control_prior_stall :
    SeedAutarky.step (control false) = control false ∧
    ReciprocalAutarky.step (control false) = control false := by decide +kernel

theorem control_shared_fact :
    let f := control false
    let row : Clause Nat := [(0,false),(1,false),(3,true)]
    let t := snapshot (vertices f) (rounds (setup f) 1)
    let s := read t (1,true)
    row ∈ f ∧ trigger s row = true ∧
      ((0,false) ∈ row ∧ (3,true) ∈ row ∧
        (0,true) ∉ s ∧ (3,false) ∉ s ∧
        clash (read t (0,false)) = false ∧ clash (read t (3,true)) = false) ∧
      (0,false) ∈ read t (0,false) ∧ (0,false) ∈ read t (3,true) ∧
      (0,false) ∉ s ∧
      (0,false) ∈ read (snapshot (vertices f) (rounds (setup f) 2)) (1,true) := by
  dsimp only
  refine ⟨?_,?_,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> decide +kernel

private theorem good_fixed :
    close (setup (control false)) = rounds (setup (control false)) 4 :=
  close_of_fixed (by decide +kernel) (by decide +kernel)

private theorem changed_fixed :
    close (setup (control true)) = rounds (setup (control true)) 1 :=
  close_of_fixed (by decide +kernel) (by decide +kernel)

theorem control_removed :
    step (control false) = [] ∧ step (control true) = control true := by
  constructor
  · unfold step domain table
    rw [good_fixed]
    decide +kernel
  · unfold step domain table
    rw [changed_fixed]
    decide +kernel

theorem control_answer : process (control false) = some true := by
  rw [process,control_removed.1]
  decide +kernel

theorem changed_satisfiable : (control true).Satisfiable := by
  refine ⟨fun v => v == 3,?_⟩
  decide +kernel

end CanonicalResidual.SeedAutarky.Consensus
