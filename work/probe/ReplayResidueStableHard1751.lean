import ModThreeResidueStableHardRaw

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.StableHard.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree

set_option maxHeartbeats 7500000
set_option maxRecDepth 23500

def cross : ResidueReadouts.Input := ([[1,1],[1,1]],[((0,0),(1,0))])

theorem cross_replay :
    (cells cross).length = 6 ∧ (paddedCells cross).length = 7 ∧
      ((paddedCells cross).map Alias.key).Nodup ∧
      Alias.Fixed.productive (paddedCells cross) = false ∧
      Alias.Fixed.finish (paddedCells cross) = none := by
  decide +kernel

def triangle : Graph := ⟨[0,1,2],[(0,1),(0,2),(1,2)]⟩

def clique : Graph := ⟨[0,1,2,3],[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]⟩

private theorem triangle_colours : triangle ∈ ThreeColoring := by
  rw [mem_KColoring_iff]
  refine ⟨id,?_ ,?_⟩
  · intro v hv
    simp [triangle] at hv
    simp only [id_eq]
    omega
  · intro u _ v _ edge
    exact (Graph.toSimpleGraph_adj.mp edge).1

private theorem clique_vertices : ∀ i : Fin 4,i.val ∈ clique.vertices := by decide +kernel

private theorem clique_all_edges : ∀ i j : Fin 4,i ≠ j →
    (i.val,j.val) ∈ clique.edges ∨ (j.val,i.val) ∈ clique.edges := by
  decide +kernel

private theorem clique_uncolourable : clique ∉ ThreeColoring := by
  rw [mem_KColoring_iff]
  rintro ⟨values,fit,proper⟩
  let code (i : Fin 4) : Fin 3 := ⟨values i.val,fit _ (clique_vertices i)⟩
  have inject : Function.Injective code := by
    intro i j eq
    by_contra ne
    have dist : i.val ≠ j.val := fun h => ne (Fin.ext h)
    have edge := Graph.toSimpleGraph_adj.mpr ⟨dist,clique_all_edges i j ne⟩
    exact proper _ (clique_vertices i) _ (clique_vertices j) edge (congrArg Fin.val eq)
  have count := Fintype.card_le_of_injective code inject
  simp at count

theorem fixed_points_have_both_answers :
    (∃ a : Nat → Bool,Alias.Models (paddedGraph triangle) a) ∧
      (¬ ∃ a : Nat → Bool,Alias.Models (paddedGraph clique) a) ∧
      Alias.Fixed.finish (paddedGraph triangle) = none ∧
      Alias.Fixed.finish (paddedGraph clique) = none :=
  ⟨(padded_graph_exact triangle).mpr triangle_colours,
    fun found => clique_uncolourable ((padded_graph_exact clique).mp found),
    (padded_graph_stalls triangle).2.2.2.2,(padded_graph_stalls clique).2.2.2.2⟩

theorem raw_inputs_have_both_answers (p : Padding.Gadget) :
    (rawGraph p triangle).Satisfiable ∧ ¬ (rawGraph p clique).Satisfiable :=
  ⟨(raw_graph_exact p triangle).mpr triangle_colours,
    fun found => clique_uncolourable ((raw_graph_exact p clique).mp found)⟩

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.StableHard.Replay
