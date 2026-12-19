import ResidualAffineCoverSavingsHardness

namespace CanonicalResidual.AffineBinaryCover.PackingThreshold.GraphPacking.Replay

open Cslib.Logic.PL Cslib.Complexity

def path : Graph := ⟨[0,1,2],[(0,1),(1,2)]⟩

private theorem path_has_two : (⟨path,2⟩ : IndependentSetInstance) ∈ IndependentSet := by
  classical
  apply mem_IndependentSet_iff.mpr
  refine ⟨{0,2},?_,(SimpleGraph.isNIndepSet_iff ..).mpr ⟨?_,by decide⟩⟩
  · intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [path]
  · intro u hu v hv different edge
    change u ∈ ({0,2} : Finset Nat) at hu
    change v ∈ ({0,2} : Finset Nat) at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact different rfl
    · simp [Graph.toSimpleGraph_adj,path] at edge
    · simp [Graph.toSimpleGraph_adj,path] at edge
    · exact different rfl

private theorem path_lacks_three : (⟨path,3⟩ : IndependentSetInstance) ∉ IndependentSet := by
  classical
  intro hit
  obtain ⟨s,sub,known⟩ := mem_IndependentSet_iff.mp hit
  obtain ⟨indep,card⟩ := (SimpleGraph.isNIndepSet_iff ..).mp known
  have subset : s ⊆ ({0,1,2} : Finset Nat) := by
    intro v hv
    simpa [path,Finset.mem_insert,Finset.mem_singleton] using sub v hv
  have equal : s = ({0,1,2} : Finset Nat) := Finset.eq_of_subset_of_card_le subset (by rw [card]; decide)
  rw [equal] at indep
  apply indep (by simp : 0 ∈ ({0,1,2} : Finset Nat)) (by simp : 1 ∈ ({0,1,2} : Finset Nat)) (by decide)
  exact Graph.toSimpleGraph_adj.mpr ⟨by decide,Or.inl (by simp [path])⟩

theorem path_packs_two : reduce ⟨path,2⟩ ∈ WidthThree := (widthThree_exact _).mpr path_has_two

theorem path_needs_at_most_two : reduce ⟨path,3⟩ ∉ Packing :=
  fun h => path_lacks_three ((reduce_exact _).mp h)

private def firstTwo : Nat → Bool := fun v => v == 0 || v == 1
private def last : Nat → Bool := fun v => v == 2

theorem internal_edge_cancels : spread path firstTwo (edgeName (0,1)) = false := rfl

theorem crossing_edge_prevents_packing : ¬ Separate (spread path firstTwo) (spread path last) := by
  intro sep
  have edge : (1,2) ∈ CanonicalResidual.SeedAutarky.OmissionGraph.simpleEdges path := by decide
  exact sep (edgeName (1,2))
    ⟨(spread_edge firstTwo edge).trans (by decide),(spread_edge last edge).trans (by decide)⟩

theorem all_encoded_boards_satisfiable (g : Graph) : XORSAT.Satisfiable (board g) :=
  ⟨spread g (fun _ => false),spread_holds g (fun _ => false)⟩

theorem path_saves_two : reduce ⟨path,2⟩ ∈ CoverSavingsWidthThree := by
  rw [coverSavingsWidthThree_eq]
  exact path_packs_two

theorem path_does_not_save_three : reduce ⟨path,3⟩ ∉ CoverSavingsWidthThree := by
  rw [coverSavingsWidthThree_eq]
  exact fun h => path_needs_at_most_two h.1

#eval (board path).map (·.vars)

end CanonicalResidual.AffineBinaryCover.PackingThreshold.GraphPacking.Replay
