import ResidualChoiceBipartiteNative

/-! One side can use unrelated positions after the committed choices are fixed. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceBipartite

open Cslib.Logic.PL Cslib.Complexity

def greedyLeft : Rows := [[0,1,2]]
def greedyRight : Rows := [[3,4,5],[6,7,8]]
def greedyEdges : Edges :=
  ((List.range 3).flatMap fun x =>
    ((List.range 6).map (· + 3)).filterMap fun y =>
      if x = 0 ∧ (y = 4 ∨ y = 8) then none else some (x,y))

theorem greedy_can_mix_free_positions :
    trial greedyEdges greedyLeft greedyRight 0 = some [0,4,8] ∧
      (∀ j ∈ [0,1,2], ¬ Independent greedyEdges (lock greedyLeft 0 ++ lock greedyRight j)) := by
  refine ⟨by decide +kernel,?_⟩
  intro j hj
  have three : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using hj
  rcases three with rfl | rfl | rfl
  · intro claim
    exact claim (0,3) (by decide +kernel) (by decide +kernel)
  · intro claim
    exact claim (0,7) (by decide +kernel) (by decide +kernel)
  · intro claim
    exact claim (0,5) (by decide +kernel) (by decide +kernel)

def nonuniformLeft : Rows := [[0,1,2],[3,4,5]]
def nonuniformRight : Rows := [[6,7,8],[9,10,11]]

def nonuniformEdges : Edges :=
  (List.range 6).flatMap fun x =>
    ((List.range 6).map (· + 6)).filterMap fun y =>
      if (x = 0 ∨ x = 4) ∧ (y = 6 ∨ y = 10) then none else some (x,y)

private def positive (rs : Rows) : CNF Nat := rs.map (List.map (·,true))
private def negative (es : Edges) : CNF Nat := es.map fun p => [(p.1,false),(p.2,false)]

theorem uniform_orientations_can_all_miss :
    (positive (nonuniformLeft ++ nonuniformRight) ++ negative nonuniformEdges).Satisfiable ∧
      ∀ s ∈ schedules, play (nonuniformEdges,nonuniformLeft,nonuniformRight) s = none := by
  refine ⟨⟨fun v => ([0,4,6,10] : List Nat).contains v,by decide +kernel⟩,?_⟩
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoiceBipartite
