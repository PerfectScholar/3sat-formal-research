import ResidualChoiceBundleCompiledParityBundles
import ResidualChoiceBundleCompiledParityHall
import ResidualChoiceBundleCompiledParityAnchorCheck

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledParity

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open Interface (Cell)

theorem prepared_eq : prepare (family (HallProbe.Induced.fromThreeSAT source)) =
    partition.map close := by
  rw [generated_eq,prepare,block_split]

private theorem singleton_satisfies (a : Cell) (ready : ([] : Bundle) ∈ a.2) :
    Satisfies (close [a]).1 (close [a]).2 := by
  apply (close_satisfies [a]).mpr
  refine ⟨fun _ => [],fun b hb => (List.mem_singleton.mp hb).symm ▸ ready,?_⟩
  intro x hx y hy ne
  exact (ne (congrArg Prod.fst ((List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm))).elim

private theorem gates_on_partition (b : Family) (listed : b ∈ partition) :
    passes (close b) = true ∧ Anchor.reject (close b) = false := by
  have pick (i : Nat) (hi : i ∈ before ++ after) :
      passes (close [indexed i]) = true ∧ Anchor.reject (close [indexed i]) = false := by
    have sat := singleton_satisfies _ (List.contains_iff_mem.mp (List.all_eq_true.mp other_blocks_offer_empty i hi))
    exact ⟨passes_of_satisfies sat,Bool.eq_false_iff.mpr (fun yes => Anchor.reject_sound yes sat)⟩
  have parts : b ∈ before.map (fun i => [indexed i]) ∨ b = main ∨
      b ∈ after.map (fun i => [indexed i]) := by
    simpa only [partition,List.mem_append,List.mem_singleton,List.mem_cons,
      List.not_mem_nil,or_false,or_assoc] using listed
  rcases parts with left | middle | right
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp left
    exact pick i (List.mem_append_left _ hi)
  · exact middle.symm ▸ ⟨main_passes,main_escapes_anchor⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp right
    exact pick i (List.mem_append_right _ hi)

theorem compiled_parity_separates_early_and_expanded :
    source ∉ ThreeSAT ∧ AffineCertificate.reject source = true ∧
      (prepare (family (HallProbe.Induced.fromThreeSAT source))).all passes = true ∧
      Anchor.rejectThreeSAT source = false := by
  refine ⟨source_not_ThreeSAT,affine_rejects,?_,?_⟩
  · rw [prepared_eq,List.all_eq_true]
    intro board listed
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp listed
    exact (gates_on_partition b hb).1
  · rw [Anchor.rejectThreeSAT,prepared_eq,List.any_eq_false]
    intro board listed
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp listed
    exact Bool.eq_false_iff.mp (gates_on_partition b hb).2

theorem compiled_parity_main_unsatisfiable :
    ¬ Satisfies (close main).1 (close main).2 := by
  intro satMain
  apply source_not_ThreeSAT
  apply (fromThreeSAT_prepare_exact source).mpr
  intro board listed
  rw [prepared_eq] at listed
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp listed
  have parts : b ∈ before.map (fun i => [indexed i]) ∨ b = main ∨
      b ∈ after.map (fun i => [indexed i]) := by
    simpa only [partition,List.mem_append,List.mem_singleton,List.mem_cons,
      List.not_mem_nil,or_false,or_assoc] using hb
  rcases parts with left | rfl | right
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp left
    exact singleton_satisfies _ (List.contains_iff_mem.mp (List.all_eq_true.mp
      other_blocks_offer_empty i (List.mem_append_left _ hi)))
  · exact satMain
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp right
    exact singleton_satisfies _ (List.contains_iff_mem.mp (List.all_eq_true.mp
      other_blocks_offer_empty i (List.mem_append_right _ hi)))

theorem compiled_parity_component_count :
    (prepare (family (HallProbe.Induced.fromThreeSAT source))).length = 49 := by
  rw [prepared_eq,List.length_map]
  decide +kernel


set_option maxRecDepth 12000 in
theorem compiled_parity_shape_counts :
    (HallProbe.Induced.fromThreeSAT source).1.1.length = 192 ∧ main.length = 96 := by
  rw [generated_eq]
  decide +kernel

theorem compiled_parity_anchor_certificate_counts :
    deletions.size = 977 ∧ failures.size = 96 ∧
      (failures.toList.filter Prod.snd).length = 8 := by
  decide +kernel

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledParity
