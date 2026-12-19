import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutRace
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race

open SignedSharing (Source)

set_option maxHeartbeats 1300000

theorem inward_race : finds inward = true := by decide

theorem inward_finished (cap : Nat) : solve cap inward = some true := by
  simp [solve,inward_race]

def oppositeTwins : Query := ([(0,2,3),(1,2,3)],0,1)

theorem twins_satisfiable : Pinned oppositeTwins := by
  refine ⟨fun v => v == 0 || v == 2,?_,rfl,rfl⟩
  intro r hr
  simp only [oppositeTwins,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem twins_same_profile : SameProfile oppositeTwins 2 3 := by
  intro i
  cases i with
  | zero => decide
  | succ n =>
    have high : oppositeTwins.2.1 ∈ (frame oppositeTwins).2.1 := by decide
    have low : oppositeTwins.2.2 ∈ (frame oppositeTwins).2.1 := by decide
    have h := wave_nested high (Nat.succ_le_succ (Nat.zero_le n))
    have l := wave_nested low (Nat.succ_le_succ (Nat.zero_le n))
    exact ⟨⟨fun _ => h (by decide),fun _ => h (by decide)⟩,
      ⟨fun _ => l (by decide),fun _ => l (by decide)⟩⟩

theorem twins_need_different_values {a : Nat → Bool} (model : Source oppositeTwins.1 a)
    (high : a 0 = true) (low : a 1 = false) : a 2 ≠ a 3 := by
  intro same
  have fst := model (0,2,3) (by decide)
  have snd := model (1,2,3) (by decide)
  change a 0 = a 2 ∨ a 0 = a 3 at fst
  change a 1 = a 2 ∨ a 1 = a 3 at snd
  rw [← same,or_self,high] at fst
  rw [← same,or_self,low] at snd
  exact Bool.noConfusion (fst.trans snd.symm)

theorem no_profile_model :
    ¬ ∃ a, Source oppositeTwins.1 a ∧ a 0 = true ∧ a 1 = false ∧
      ∀ u v, SameProfile oppositeTwins u v → a u = a v := by
  rintro ⟨a,model,hi,lo,agrees⟩
  exact twins_need_different_values model hi lo (agrees 2 3 twins_same_profile)

theorem twins_race_declines : finds oppositeTwins = false := by decide

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race
