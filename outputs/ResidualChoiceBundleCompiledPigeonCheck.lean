import ResidualChoiceBundleCompiledPigeonBundles
import ResidualChoiceBundleCompiledPigeonHall
import ResidualChoiceBundleCompiledPigeonMain

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledPigeon

open Cslib.Logic.PL Cslib.Complexity
open Interface (Cell)

theorem prepared_eq : prepare (family (HallProbe.Induced.fromThreeSAT source)) =
    partition.map close := by
  rw [generated_eq,prepare,block_split]

private theorem singleton_passes (a : Cell) (ready : ([] : Bundle) ∈ a.2) : passes (close [a]) = true := by
  apply passes_of_satisfies
  apply (close_satisfies [a]).mpr
  refine ⟨fun _ => [],fun b hb => (List.mem_singleton.mp hb).symm ▸ ready,?_⟩
  intro x hx y hy ne
  exact (ne (congrArg Prod.fst ((List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm))).elim

private theorem in_partition_passes (b : Family) (listed : b ∈ partition) : passes (close b) = true := by
  have choose (i : Nat) (hi : i ∈ before ++ after) : passes (close [indexed i]) = true :=
    singleton_passes _ (List.contains_iff_mem.mp (List.all_eq_true.mp other_blocks_offer_empty i hi))
  have parts : b ∈ before.map (fun i => [indexed i]) ∨ b = main ∨
      b ∈ after.map (fun i => [indexed i]) := by
    simpa only [partition,List.mem_append,List.mem_singleton,List.mem_cons,
      List.not_mem_nil,or_false,or_assoc] using listed
  rcases parts with left | middle | right
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp left
    exact choose i (List.mem_append_left _ hi)
  · exact middle.symm ▸ main_passes
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp right
    exact choose i (List.mem_append_right _ hi)

theorem compiled_pigeon_false_acceptance :
    source ∉ ThreeSAT ∧
      (prepare (family (HallProbe.Induced.fromThreeSAT source))).all passes = true := by
  refine ⟨source_not_ThreeSAT,?_⟩
  rw [prepared_eq,List.all_eq_true]
  intro board listed
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp listed
  exact in_partition_passes b hb

theorem compiled_pigeon_has_unsatisfiable_passing_board :
    ∃ board ∈ prepare (family (HallProbe.Induced.fromThreeSAT source)),
      passes board = true ∧ ¬ Satisfies board.1 board.2 := by
  classical
  by_contra cannot
  have falseAcceptance := compiled_pigeon_false_acceptance
  apply falseAcceptance.1
  apply (fromThreeSAT_prepare_exact source).mpr
  intro board listed
  by_contra rejects
  exact cannot ⟨board,listed,List.all_eq_true.mp falseAcceptance.2 board listed,rejects⟩

theorem compiled_pigeon_component_count :
    (prepare (family (HallProbe.Induced.fromThreeSAT source))).length = 67 := by
  rw [prepared_eq,List.length_map]
  decide +kernel

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledPigeon
