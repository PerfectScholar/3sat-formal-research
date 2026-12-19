import ResidualChoiceFrontierMajorityValueSplitMergeOrderNative
import ResidualChoiceFrontierMajorityValueSplitMergeExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.Roles

open Cslib.Complexity

def needsFlip : Form := [[0,1,2],[2,3,4]]
def afterFlip : Form := [[0,1,2],[4,3,2]]

private theorem needsFlip_triples : Triples needsFlip := by
  intro r hr
  simp only [needsFlip,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> decide

theorem needsFlip_unfaithful : ¬ Faithful needsFlip := by
  intro h
  have roles := faithful_roles needsFlip_triples h
  exact roles.start_end (starts_here (a := 2) (m := 3) (b := 4) (by decide))
    (ends_here (a := 0) (m := 1) (b := 2) (by decide))

private theorem known_flip : Flips needsFlip afterFlip :=
  .cons (.inl rfl) (.cons (.inr rfl) .nil)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
private theorem afterFlip_verified : TernarySharing.checkTernary afterFlip = some true := by decide +kernel

theorem needsFlip_synthesized : ∃ g,chooseOrder needsFlip = some g ∧
    Flips needsFlip g ∧ Faithful g := by
  have good := (TernarySharing.checkTernary_exact afterFlip_verified).mp rfl
  obtain ⟨g,found⟩ := chooseOrder_complete needsFlip_triples ⟨afterFlip,known_flip,good⟩
  exact ⟨g,found,chooseOrder_sound found⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
theorem crossed_colorable_but_no_order :
    TwoSAT.solve (colorCNF crossed) = true ∧ chooseOrder crossed = none := by decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.Roles
