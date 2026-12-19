import ResidualChainResourceTicketParityGuardNative
import ResidualChainResourceTicketQuotientAutarkyControls

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.ParityGuards.Controls

open Cslib.Logic.PL Cslib.Complexity
open LiveDemand

private abbrev source := Split.Controls.source

private theorem shape (b : Bool) : (source b).IsExactThreeDistinct := by
  apply (EUThreeSAT.syntaxCheck_iff _).mp
  cases b <;> decide +kernel

theorem guards_hide_opposite_answers (cap : Nat) :
    declineCheck cap (rawGuarded cap (source false)) = true ∧
    declineCheck cap (rawGuarded cap (source true)) = true ∧
    ¬ (rawGuarded cap (source false)).Satisfiable ∧ (rawGuarded cap (source true)).Satisfiable := by
  obtain ⟨no,yes⟩ := Barrier.Controls.opposite_padded_answers cap
  have noSource : ¬ (source false).Satisfiable := fun h => no ((Barrier.raw_sat cap _).mpr h)
  have yesSource : (source true).Satisfiable := (Barrier.raw_sat cap _).mp yes
  exact ⟨raw_declines cap (shape false),raw_declines cap (shape true),
    fun h => noSource ((rawGuarded_sat cap _).mp h),(rawGuarded_sat cap _).mpr yesSource⟩

theorem compare_padding_and_guards {cap : Nat} (enough : 3 ≤ cap) :
    AutarkyRecovery.inspect cap (Barrier.raw cap (source false)) = some false ∧
    AutarkyRecovery.inspect cap (Barrier.raw cap (source true)) = some true ∧
    AutarkyRecovery.inspect cap (rawGuarded cap (source false)) = none ∧
    AutarkyRecovery.inspect cap (rawGuarded cap (source true)) = none := by
  obtain ⟨no,yes⟩ := AutarkyRecovery.Controls.both_padded_decided enough
  exact ⟨no,yes,recovery_declines (shape false),recovery_declines (shape true)⟩

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.ParityGuards.Controls
