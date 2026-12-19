import ResidualChoiceFrontierMajorityValueSplitMergeMiddleSynthesis

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.MiddleChoice

def needsMiddleChange : Form := [[2,0,1],[0,2,3]]

def changedMiddle : Form := [[2,0,1],[2,0,3]]

def fourTripleObstruction : Form := [[0,1,2],[0,1,3],[0,2,3],[1,2,3]]

private theorem needsMiddleChange_triples : Roles.Triples needsMiddleChange := by
  intro r seen
  simp only [needsMiddleChange,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl <;> decide

theorem aliases_reused_in_two_rows : representative needsMiddleChange 1 =
    representative needsMiddleChange 3 := by
  have same := share_pair_alias ((link_of_row needsMiddleChange_triples
    (show [2,0,1] ∈ needsMiddleChange by decide)).rotate.rotate)
    ((link_of_row needsMiddleChange_triples (show [0,2,3] ∈ needsMiddleChange by decide)).rotate.rotate.swap)
  exact representative_agrees (row_names (show [2,0,1] ∈ needsMiddleChange by decide) (by decide)) same

theorem fixed_middle_declines : Roles.chooseOrder needsMiddleChange = none := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
private theorem changedMiddle_verified : TernarySharing.checkTernary changedMiddle = some true := by
  decide +kernel

theorem free_middle_accepts : ∃ g,chooseMiddleOrder needsMiddleChange = some g := by
  apply (chooseMiddleOrder_exact needsMiddleChange_triples).mpr
  exact ⟨changedMiddle,.cons (.refl _) (.cons (List.Perm.swap 2 0 [3]) .nil),
    (TernarySharing.checkTernary_exact changedMiddle_verified).mp rfl⟩

theorem four_triples_have_no_faithful_order : ¬ ∃ g,RowPerms fourTripleObstruction g ∧ Faithful g := by
  have width : Roles.Triples fourTripleObstruction := by
    intro r seen
    simp only [fourTripleObstruction,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl <;> decide
  intro witness
  obtain ⟨d,ready⟩ := (faithful_order_iff_ready width).mp witness
  have shared := share_pair_alias ((link_of_row width
    (show [0,1,2] ∈ fourTripleObstruction by decide)).rotate.rotate)
    ((link_of_row width (show [0,1,3] ∈ fourTripleObstruction by decide)).rotate.rotate)
  have apart := (ready.1 (link_of_row width (show [0,2,3] ∈ fourTripleObstruction by decide))).2.2
  exact apart (alias_keeps_role ready.1 shared)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.MiddleChoice
