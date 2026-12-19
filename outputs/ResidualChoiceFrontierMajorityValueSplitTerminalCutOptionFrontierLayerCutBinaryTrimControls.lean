import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim

open SignedSharing (Source rowHolds)

set_option maxHeartbeats 1200000

def recentered : Query := ((Race.combined 1).1 ++ [(7,2,8)],0,1)

theorem recentered_same_support :
    (Race.linked 1).1.map (fun t => (Pivot.rowNames t).toFinset) =
      recentered.1.map (fun t => (Pivot.rowNames t).toFinset) := by decide

theorem recentered_same_seed : seed recentered = seed (Race.linked 1) := by decide

theorem recentered_retained : (7,2,8) ∈ (trim recentered).1 := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_append_right _ List.mem_cons_self,?_⟩
  change keep (0,1) (seed recentered) (7,2,8) = true
  have wide : Separator.GroundRows.rowReport (0,1) (7,2,8) = none := by decide
  rw [keep,wide,recentered_same_seed]
  apply (canFail_exact (seed_width (Race.linked 1)) _).mpr
  let a (v : Nat) := v == 0 || v == 7
  refine ⟨a,(seed_linked_exact 1 a).mpr (by decide),?_⟩
  change ¬ (a 7 = a 2 ∨ a 7 = a 8)
  decide

theorem original_connector_removed : (2,7,8) ∉ (trim (Race.linked 1)).1 := by
  rw [trim_linked_exact]
  decide

theorem recentered_pinned : Pinned recentered := by
  let a (v : Nat) := v == 0 || v == 8
  refine ⟨a,?_,rfl,rfl⟩
  intro t used
  change t ∈ [(2,3,4),(5,2,3),(6,2,4),(0,7,8),(1,7,8),(7,2,8)] at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inl rfl
  · exact .inl rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim
