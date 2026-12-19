import ResidualChainResourceTicketQuotientAutarkyNative
import ResidualChainResourceTicketQuotientBarrierControls

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.AutarkyRecovery.Controls

open Cslib.Logic.PL Cslib.Complexity
open LiveDemand

set_option maxHeartbeats 650000

private abbrev source := Split.Controls.source

private theorem shape (b : Bool) : (source b).IsExactThreeDistinct := by
  apply (EUThreeSAT.syntaxCheck_iff _).mp
  cases b <;> decide +kernel

private theorem small (b : Bool) : (source b).distinctVars.length ≤ 3 := by
  cases b <;> decide +kernel

attribute [local irreducible] inspect Barrier.raw in
theorem both_padded_decided {cap : Nat} (enough : 3 ≤ cap) :
    inspect cap (Barrier.raw cap (source false)) = some false ∧
      inspect cap (Barrier.raw cap (source true)) = some true := by
  have hit (b : Bool) := padded_small (shape b) ((small b).trans enough)
  obtain ⟨no,yes⟩ := Barrier.Controls.opposite_padded_answers cap
  constructor
  · have reached := hit false
    cases found : inspect cap (Barrier.raw cap (source false)) with
    | none => simp [found] at reached
    | some b =>
      cases b with
      | false => rfl
      | true => exact (no ((inspect_exact found).mp rfl)).elim
  · have reached := hit true
    cases found : inspect cap (Barrier.raw cap (source true)) with
    | none => simp [found] at reached
    | some b =>
      have positive : b = true := (inspect_exact found).mpr yes
      simp [positive]

theorem both_padded_recovered {cap : Nat} (enough : 3 ≤ cap) :
    Barrier.declineCheck cap (Barrier.raw cap (source false)) = true ∧
    Barrier.declineCheck cap (Barrier.raw cap (source true)) = true ∧
    inspect cap (Barrier.raw cap (source false)) = some false ∧
    inspect cap (Barrier.raw cap (source true)) = some true :=
  ⟨(Barrier.Controls.both_padded_decline cap).1,(Barrier.Controls.both_padded_decline cap).2,
    both_padded_decided enough⟩

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.AutarkyRecovery.Controls
