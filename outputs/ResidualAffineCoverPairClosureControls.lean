import ResidualAffineCoverPairClosureSolve
import ResidualAffineCoverPairClosureGreatest
import ResidualAffineCoverClosureControls

namespace CanonicalResidual.PhaseJoin.AffineCoverPairClosure.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineCoverLeaf (Query)
open AffineCoverClosure (cube opposite_cubes_reach_stable_boards_immediately)
open PairEraseSemantic (emptyCube liveCube)

set_option maxRecDepth 14500
set_option maxHeartbeats 7500000

def cascade (last : Bool) : Query :=
  ([],[[⟨[0],false⟩,⟨[1],false⟩],[⟨[0],false⟩,⟨[1],true⟩],
    [⟨[0],true⟩,⟨[2],false⟩],
    [⟨[2],true⟩,⟨[3],false⟩,⟨[4],false⟩],[⟨[2],true⟩,⟨[3],false⟩,⟨[4],true⟩],
    [⟨[3],true⟩,⟨[5],false⟩],[⟨[3],last⟩,⟨[5],true⟩]])

def pendingCounts (q : Query) : List Nat :=
  (List.range 6).map fun n => (step^[n] q).2.length

theorem both_cascades_require_a_pair_to_start :
    AffineCoverClosure.close (cascade false) = cascade false ∧
    AffineCoverClosure.close (cascade true) = cascade true ∧
    pendingCounts (cascade false) = [7,5,4,2,1,0] ∧ pendingCounts (cascade true) = [7,5,4,2,1,0] := by
  decide +kernel

theorem both_cascades_return_opposite_answers :
    run (cascade false) = some true ∧ run (cascade true) = some false := by
  decide +kernel

theorem both_cascade_answers_are_exact :
    AffineCoverLeaf.SAT (cascade false) ∧ ¬ AffineCoverLeaf.SAT (cascade true) := by
  refine ⟨(run_exact both_cascades_return_opposite_answers.1).mp rfl,?_⟩
  intro sat
  exact Bool.false_ne_true ((run_exact both_cascades_return_opposite_answers.2).mpr sat)

theorem exact_ternary_cubes_still_stall :
    close (cube emptyCube) = cube emptyCube ∧ close (cube liveCube) = cube liveCube ∧
    run (cube emptyCube) = none ∧ run (cube liveCube) = none := by
  decide +kernel

theorem exact_ternary_cubes_have_opposite_answers :
    ¬ AffineCoverLeaf.SAT (cube emptyCube) ∧ AffineCoverLeaf.SAT (cube liveCube) :=
  opposite_cubes_reach_stable_boards_immediately.2.2

end CanonicalResidual.PhaseJoin.AffineCoverPairClosure.Controls

