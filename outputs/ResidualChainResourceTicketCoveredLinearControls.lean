import ResidualChainResourceTicketCoveredLinearNative
import ResidualHornPairLinearFixtures

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.CoveredLinear.Controls

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock

private def source (possible : Bool) : CNF Nat :=
  if possible then HornPair.exampleSat else HornPair.exampleUnsat

private def balanced (possible : Bool) : CNF Nat := DenseLinearPadding.pad (source possible)

private theorem shape (possible : Bool) : HornPair.LinearThree (balanced possible) := by
  apply DenseLinearPadding.pad_linear
  cases possible
  · exact HornPair.example_linear
  · exact HornPair.example_sat_linear

theorem opposite_fixtures_decline (cap : Nat) :
    declineCheck cap (raw cap (balanced false)) = true ∧ ¬ (raw cap (balanced false)).Satisfiable ∧
      declineCheck cap (raw cap (balanced true)) = true ∧ (raw cap (balanced true)).Satisfiable := by
  have preserved (b : Bool) := (raw_sat cap (balanced b)).trans (DenseLinearPadding.pad_sat (source b))
  exact ⟨raw_declines cap (shape false) (DenseLinearPadding.pad_both_signs _),
    fun h => HornPair.example_unsat ((preserved false).mp h),
    raw_declines cap (shape true) (DenseLinearPadding.pad_both_signs _),
    (preserved true).mpr HornPair.example_sat⟩

theorem single_sign_blocks_orientation : Orientation.Renamable DenseLinearPadding.table ∧
    ¬ Orientation.Renamable LinearNonHornPadding.block := by
  refine ⟨⟨fun _ => true,?_⟩,LinearNonHornPadding.block_not_horn⟩
  intro r hr
  change (r.filter Prod.snd).length ≤ 1
  have checked : (PolarityChange.formula (fun _ => true) DenseLinearPadding.table).all
      (fun row => decide ((row.filter Prod.snd).length ≤ 1)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r hr)

theorem block_edit : LinearNonHornPadding.block = DenseLinearPadding.table.set 3 [(0,false),(3,false),(6,true)] := by
  decide +kernel

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.CoveredLinear.Controls
