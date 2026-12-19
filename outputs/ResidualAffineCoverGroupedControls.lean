import ResidualAffineCoverGroupedNative
import ResidualAffineCoverGuardScopePairSharedControls

namespace CanonicalResidual.PhaseJoin.AffineCoverGrouped.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (shift)

set_option maxRecDepth 14500
set_option maxHeartbeats 8500000

def face : Eqn := ⟨[1],false⟩

def three (flipped : Bool) : Query :=
  ([],[[face,⟨[2],false⟩],[face,⟨[3],false⟩],[face,⟨[2,3],flipped⟩]])

def raw (flipped : Bool) : CNF Nat :=
  [[(1,true),(2,true),(4,true)],[(1,true),(2,true),(4,false)],
   [(1,true),(3,true),(5,true)],[(1,true),(3,true),(5,false)],
   [(1,true),(2,true),(3,!flipped)],[(1,true),(2,false),(3,flipped)]]

theorem both_affine_inputs_decline_pair_closure :
    AffineCoverPairClosure.run (three false) = none ∧
      AffineCoverPairClosure.run (three true) = none := by
  decide +kernel

theorem one_sign_changes_group_coverage :
    (enclosedRows (prepare (three false)) face).length = 3 ∧
    (enclosedRows (prepare (three true)) face).length = 3 ∧
    kills (prepare (three false)) face = true ∧
    kills (prepare (three true)) face = false ∧
    run (three false) = some true ∧ run (three true) = none := by
  decide +kernel

theorem raw_entry_advances_on_the_same_configuration :
    AffineCoverGuard.Restriction.ScopePair.Shared.run (raw false) = none ∧
    AffineCoverGuard.Restriction.ScopePair.Shared.run (raw true) = none ∧
    runCNF (raw false) = some true ∧ runCNF (raw true) = none := by
  decide +kernel

private def fanoQuery : Query :=
  AffineCoverGuard.Restriction.ScopePair.Shared.compile (shift NAE.fano)

theorem fano_grouping_has_no_move :
    AffineCoverPairClosure.close fanoQuery = fanoQuery ∧ equations fanoQuery = [] ∧
      (candidates (prepare fanoQuery)).all
        (fun e => AffineWidthTwo.implies (fanoQuery.1,e) ||
          decide ((enclosedRows (prepare fanoQuery) e).length ≤ 1)) = true := by
  decide +kernel

theorem fano_still_unresolved : runCNF NAE.fano = none ∧ ¬ NAE.fano.Satisfiable := by
  have checked : EUThreeSAT.syntaxCheck NAE.fano = true := by decide +kernel
  have pending : fanoQuery.2.isEmpty = false := by decide +kernel
  have previous := AffineCoverGuard.Restriction.ScopePair.Shared.Controls.shared_fano_still_stalls
  have abstains : AffineCoverPairClosure.run fanoQuery = none := by
    simpa [AffineCoverGuard.Restriction.ScopePair.Shared.run,checked,fanoQuery] using previous.1
  have noChange : tighten fanoQuery = fanoQuery := by simp [tighten,fano_grouping_has_no_move.2.1]
  change (if EUThreeSAT.syntaxCheck NAE.fano then run fanoQuery else none) = none ∧ _
  exact ⟨by simp [checked,run,fano_grouping_has_no_move.1,pending,noChange,abstains],previous.2⟩

end CanonicalResidual.PhaseJoin.AffineCoverGrouped.Controls

