import ResidualSinglePivotSemanticHardness
import ResidualMonotoneSelectorAffineBinaryReadoutControls

namespace CanonicalResidual.SinglePivotSemantic

open Cslib.Logic.PL
open PairEraseSemantic (guarded emptyCube emptyCube_width)

set_option maxRecDepth 12000
set_option maxHeartbeats 5600000

open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective

def missing : CNF Nat := emptyCube.drop 1

def malformed : CNF Nat := [(2,true),(4,false),(3,false)] :: (guarded emptyCube).drop 1

def canonicalName (v : Nat) : Nat :=
  if v = 1 then 2 else if v = 2 then 4 else if v = 3 then 6 else if v = 4 then 8 else 2*(v-10)+3

theorem old_ternary_fixture_is_guarded_cube :
    BinaryReadout.hardExterior.relabel canonicalName = guarded emptyCube ∧
      (BinaryReadout.hardExterior.distinctVars.map canonicalName).Nodup ∧
      recover (BinaryReadout.hardExterior.relabel canonicalName) = some emptyCube := by
  decide +kernel

theorem wire_polarity_is_checked :
    candidate malformed = emptyCube ∧ recover malformed = none := by
  decide +kernel

theorem a_missing_clause_reappears_in_exact_answer :
    eraseAtZero (wrap emptyCube) ∧ ¬ eraseAtZero (wrap missing) := by
  have well : missing.IsExactThreeDistinct := (Cslib.Complexity.EUThreeSAT.syntaxCheck_iff _).mp
    (by decide +kernel)
  have live : missing.Satisfiable := ⟨fun _ => true,by decide +kernel⟩
  exact ⟨(wrap_exact emptyCube_width).mpr PairEraseSemantic.emptyCube_unsat,
    fun bad => (wrap_exact well).mp bad live⟩

theorem shared_binary_check_declines_both :
    BinaryReadout.criterion [] (wrap emptyCube,0) = false ∧
      BinaryReadout.criterion [] (wrap missing,0) = false ∧
      recover (guarded missing) = some missing := by
  decide +kernel

end CanonicalResidual.SinglePivotSemantic

