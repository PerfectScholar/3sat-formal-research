import ResidualSignedIncidenceSaturation
import ResidualThreeBoundaryNeutralPadding

namespace CanonicalResidual.TwoTerminal.SignedIncidence.Components

open Cslib.Logic.PL

def cascade : CNF Nat :=
  [[(0,true),(1,false),(3,true)],[(1,true),(2,false),(4,true)],[(2,true),(0,false),(5,true)],
    [(3,true),(6,true),(7,true)],[(3,false),(8,true),(9,true)]]

def afterCycle : CNF Nat := [[(3,true),(6,true),(7,true)],[(3,false),(8,true),(9,true)]]

def afterPath : CNF Nat := [[(6,true),(7,true),(8,true),(9,true)]]

theorem cascade_linear : HornPair.LinearThree cascade := by
  unfold HornPair.LinearThree
  decide +kernel

theorem cascade_initial_scope : (inside cascade).toFinset = {0,1,2} := by decide +kernel

theorem cascade_first : compile cascade = afterCycle := by decide +kernel

theorem cascade_second_scope : inside afterCycle = [3] := by decide +kernel

theorem cascade_second : compile afterCycle = afterPath := by decide +kernel

theorem cascade_stable : stabilize cascade = afterPath := by
  have empty : inside afterPath = [] := by decide +kernel
  have enough : ∃ n, cascade.numVars = n+1+1 := ⟨8,by decide⟩
  obtain ⟨n,eq⟩ := enough
  unfold stabilize
  rw [eq,rounds_succ,cascade_first,rounds_succ,cascade_second]
  exact idle_rounds empty n

end CanonicalResidual.TwoTerminal.SignedIncidence.Components
