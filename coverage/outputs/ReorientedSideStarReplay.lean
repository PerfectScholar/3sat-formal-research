import ReorientedSideStarNative

namespace CanonicalResidual.Coverage.ReorientedSideStar

open Cslib.Logic.PL
open ProjectionWidth.ChoiceBipartite

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

def replayCenter : Clause Nat := [(0,true),(1,true),(2,true)]

/-- Leaf rows come first and one negative pair is reversed. Every center
option conflicts with the whole first leaf, so the expected answer is false. -/
def strictInput : Formula :=
  [[(3,false),(0,false)],[(0,false),(4,false)],[(1,false),(3,false)],
    [(1,false),(4,false)],[(2,false),(3,false)],[(2,false),(4,false)],
    [(2,false),(5,false)],[(3,true),(4,true)],[(5,true)],replayCenter]

theorem one_change_insufficient :
    SideProjectionStar.recognizes (raiseCenter strictInput replayCenter) = false ∧
    SideProjectionStar.recognizes (strictInput.map (orientFrom replayCenter)) = false := by
  constructor <;> decide +kernel

theorem picks_center : firstCenter strictInput = some replayCenter := by
  decide +kernel

theorem raw_star_declines : SideProjectionStar.recognizes strictInput = false := by
  decide +kernel

theorem raw_solver_declines : SideProjection.solveCNF strictInput = none := by
  decide +kernel

theorem advances : run strictInput = some false := by
  decide +kernel

theorem strict_gain :
    SideProjection.solveCNF strictInput = none ∧ run strictInput = some false ∧
    ¬strictInput.Satisfiable := by
  refine ⟨raw_solver_declines,advances,?_⟩
  intro model
  exact Bool.false_ne_true ((run_sound advances).mpr model)

theorem portfolio_strict_gain :
    SideProjection.solveCNF strictInput = none ∧ portfolio strictInput = some false ∧
    ¬strictInput.Satisfiable :=
  ⟨raw_solver_declines,by simp only [portfolio,raw_solver_declines,Option.orElse_none,advances],strict_gain.2.2⟩

theorem properly_extends_the_gate :
    ¬ SideProjectionStar.Family strictInput ∧ ExtendedFamily strictInput := by
  constructor
  · intro old
    rw [← SideProjectionStar.recognizes_exact,raw_star_declines] at old
    contradiction
  · apply (recognizes_exact _).mp
    decide +kernel

end CanonicalResidual.Coverage.ReorientedSideStar

#print axioms CanonicalResidual.Coverage.ReorientedSideStar.portfolio_strict_gain
#print axioms CanonicalResidual.Coverage.ReorientedSideStar.properly_extends_the_gate

