import ResidualChainResourceTicketQuotientNative
import ResidualChainResourceLiveDemandSplitControls
import ResidualChainResourceMatchingOrder

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.Controls

open Cslib.Logic.PL Cslib.Complexity
open LiveDemand
open Hardness (ticket)

set_option maxHeartbeats 520000
set_option maxRecDepth 7000

private abbrev src := Split.Controls.source

def raw (sign : Bool) : CNF Nat := Split.encode (src sign)

private theorem well (sign : Bool) : (src sign).IsExactThreeDistinct := by
  apply (EUThreeSAT.syntaxCheck_iff _).mp
  cases sign <;> decide +kernel

theorem input_ticket_count (sign : Bool) : (board (raw sign)).distinctVars.length = 54 := by
  rw [raw,board_image]
  cases sign <;> decide +kernel

theorem recovered_count (sign : Bool) : (prepare (raw sign)).distinctVars.length = 3 := by
  rw [raw,residual_name_count (well sign)]
  cases sign <;> decide +kernel

private def up : Nat := ticket (Split.hub 0,true)
private def down : Nat := ticket (Split.hub 0,false)

private theorem matcher_misses (sign : Bool) : attempt (raw sign) (demands (raw sign)) = none := by
  have a : (32,up,true) ∈ offerPool (demands (raw sign)) := by
    rw [raw,Split.encode,Hardness.demands_encode]
    cases sign <;> decide +kernel
  have b : (8,down,true) ∈ offerPool (demands (raw sign)) := by
    rw [raw,Split.encode,Hardness.demands_encode]
    cases sign <;> decide +kernel
  have c : (35,up,true) ∈ offerPool (demands (raw sign)) := by
    rw [raw,Split.encode,Hardness.demands_encode]
    cases sign <;> decide +kernel
  have ab : clash (collisionTable (raw sign)) up down = true := by
    rw [raw,Split.encode,Hardness.table_encode]
    cases sign <;> decide +kernel
  have bc : clash (collisionTable (raw sign)) down up = true := by
    rw [raw,Split.encode,Hardness.table_encode]
    cases sign <;> decide +kernel
  have ac : clash (collisionTable (raw sign)) up up = false := by
    rw [raw,Split.encode,Hardness.table_encode]
    cases sign <;> decide +kernel
  exact inconsistent_classes_decline a b c (by decide) (by decide) (by decide) ab bc ac

attribute [local irreducible] attempt LiveDemand.trimmed in
theorem prior_misses_both (sign : Bool) : LiveDemand.inspect (raw sign) = none := by
  have fixed : LiveDemand.trimmed (raw sign) = demands (raw sign) := Split.encode_fixed _ (well sign)
  rw [LiveDemand.inspect,fixed,matcher_misses]
  rfl

attribute [local irreducible] prepare inspect in
theorem quotient_decides_both : inspect 3 (raw false) = some false ∧ inspect 3 (raw true) = some true := by
  have produces (sign : Bool) : (inspect 3 (raw sign)).isSome = true := by
    have ready : checked (raw sign) = true := Hardness.checked_encode _
    exact inspect_small ready ((recovered_count sign).le)
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (produces false)
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (produces true)
  have notB : b = false := Bool.eq_false_of_not_eq_true fun yes =>
    Split.Controls.opposite_answers.1 ((inspect_exact hb).mp yes)
  have isC : c = true := (inspect_exact hc).mpr Split.Controls.opposite_answers.2
  exact ⟨notB ▸ hb,isC ▸ hc⟩

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.Controls
