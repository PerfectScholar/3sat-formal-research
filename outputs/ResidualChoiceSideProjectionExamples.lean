import ResidualChoiceSideProjectionNative
import ResidualChoiceBipartiteExamples

/-! The uniform schedule obstruction collapses to units, but a genuinely ternary
projected denial cannot in general be represented by existential 2-CNF. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection

open Cslib.Logic.PL Cslib.Complexity BoundaryStates GuardedCoreProjection

def oldMiss : Choices := (nonuniformEdges,nonuniformLeft,nonuniformRight)

theorem fourRows_project :
    units oldMiss = [1,2,3,5] ∧
    project oldMiss = [[(0,true)],[(4,true)],[(1,false)],[(2,false)],[(3,false)],[(5,false)]] := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem fourRows_decided :
    (∀ s ∈ schedules, play oldMiss s = none) ∧ tryCNF (source oldMiss) = some true := by
  exact ⟨uniform_orientations_can_all_miss.2, by decide +kernel⟩

def blocked : Choices := ([(0,2),(0,3),(1,2),(1,3)],[[0,1]],[[2,3]])

theorem blocked_refuted : tryCNF (source blocked) = some false := by decide +kernel

def ternary : Choices := ([(0,6),(2,7),(4,8)],[[0,1],[2,3],[4,5]],[[6,7,8]])

theorem ternary_survives :
    shape ternary = true ∧
    (project ternary).length = 4 ∧ [(0,false),(2,false),(4,false)] ∈ project ternary ∧
    tryCNF (source ternary) = none := by decide +kernel

private def first (v : Nat) : Bool := ([1,2,4] : List Nat).contains v
private def second (v : Nat) : Bool := ([0,3,4] : List Nat).contains v
private def third (v : Nat) : Bool := ([0,2,5] : List Nat).contains v

theorem ternary_majority_failure : ¬ MajorityClosed (fun a => (project ternary).eval a = true) := by
  intro closed
  have model := closed first second third (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have bad : (project ternary).eval (fun v => majority (first v) (second v) (third v)) = false :=
    by decide +kernel
  exact Bool.noConfusion (bad.symm.trans model)

theorem ternary_no_binary_projection (f : CNF Nat) (names : List Nat)
    (width : ∀ r ∈ f, r.length ≤ 2) :
    ¬ ∀ a, (project ternary).eval a = true ↔ Projects f names a := by
  intro exactness
  apply ternary_majority_failure
  intro a b c ha hb hc
  exact (exactness _).mpr (BinaryCoreSummary.projected_majority f names width a b c
    ((exactness _).mp ha) ((exactness _).mp hb) ((exactness _).mp hc))

end CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection
