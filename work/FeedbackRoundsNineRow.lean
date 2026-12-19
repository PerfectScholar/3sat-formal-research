import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorFeedbackRounds

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.FeedbackRounds

open SignedSharing (Form)
open SharedSchedules (jobs)
open Cslib.Logic.PL

set_option maxHeartbeats 4300000
set_option maxRecDepth 4000

def costly : Form := [(0,6,7),(0,6,2),(8,6,7),(8,8,3),(8,8,4)]

def supporting (pass : Bool) : Form :=
  [(9,if pass then 1 else 0,if pass then 1 else 0),(2,9,9),(9,9,3),(9,9,4)]

def exampleQuery (pass : Bool) : Query := (costly ++ supporting pass,(0,1))

def candidates : List Nat := [2,3,4]

theorem decisive_phase : Dominance.solve 1 (conditioned (costly,(0,1)) candidates [false,false,false]) =
    some true := by decide

theorem undecided_phase : Dominance.solve 1 (conditioned (costly,(0,1)) candidates [true,false,false]) =
    none := by decide

theorem paired_layout (pass : Bool) :
    let d := Shared.layout (exampleQuery pass) (boundaryNames (exampleQuery pass) candidates)
    d.2.2.1 = [] ∧ (jobs d).map Prod.fst = [candidates,candidates] := by
  cases pass <;> decide

theorem teaching_rejects_unknown :
    Dominance.solve 1 (conditioned (supporting true,(0,1)) candidates [true,false,false]) = some false ∧
    Dominance.solve 1 (conditioned (supporting true,(0,1)) candidates [false,false,false]) = some true := by decide

theorem teaching_keeps_unknown :
    Dominance.solve 1 (conditioned (supporting false,(0,1)) candidates [true,false,false]) = some true ∧
    Dominance.solve 1 (conditioned (supporting false,(0,1)) candidates [false,false,false]) = some false := by decide

private theorem chosen_guard_width (flag : Bool) :
    ∀ r ∈ ([[(2,flag)]] : CNF Nat),r.length ≤ 2 := by
  intro r used
  obtain rfl := List.mem_singleton.mp used
  exact Nat.succ_le_succ (Nat.zero_le 1)

theorem cached_phase_recovery (flag : Bool) :
    let old := ScheduleFeedback.observe 3 1 (costly,(0,1)) [] candidates
    let plan := PatternGuard.schedule 3 [[(2,flag)]] candidates
    ScheduleFeedback.recover candidates (ObservationCache.overlay old plan) =
      if flag then none else some [] := by
  change ScheduleFeedback.recover candidates (ObservationCache.overlay
    (ScheduleFeedback.observe 3 1 (costly,(0,1)) [] candidates)
    (PatternGuard.schedule 3 [[(2,flag)]] candidates)) = _
  have widthEmpty : ∀ r ∈ ([] : CNF Nat),r.length ≤ 2 := fun _ h => (List.not_mem_nil h).elim
  rw [ObservationCache.overlay_recovers (chosen_guard_width flag) widthEmpty (fun _ _ => rfl) (by decide)]
  cases flag <;> decide +kernel

theorem direct_entry_empty : solve 1 ([],(0,1)) [] = some true := by decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.FeedbackRounds
