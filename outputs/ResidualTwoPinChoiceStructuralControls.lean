import ResidualTwoPinChoiceStructuralReach
import ResidualTwoPinChoiceStructuralNative
import ResidualOppositeBinarySettleBasisControls

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural

open Cslib.Logic.PL
open CanonicalResidual.OppositeBinaryBalance.SettleBasis (sourceControl)

set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

private def scrambled (n : Nat) : Nat := 13 * Equiv.swap (0 : Nat) 17 n + 101

private theorem scrambled_injective : Function.Injective scrambled := by
  intro a b h
  apply (Equiv.swap (0 : Nat) 17).injective
  unfold scrambled at h
  omega

private def mixed : Sources := (sourceControl false,sourceControl true,sourceControl false)

theorem finds_renamed_mixed_after_reordering :
    (discover ((Copies.compile mixed).relabel scrambled).reverse).isSome = true :=
  discover_reaches_renamed scrambled_injective (List.reverse_perm _)

private def visibleSizes (g : CNF Nat) : Option (Nat × Nat × Nat) :=
  (discover g).map fun d => (d.2.1.length,d.2.2.1.length,d.2.2.2.length)

theorem renamed_mixed_has_three_local_scopes :
    visibleSizes ((Copies.compile mixed).relabel scrambled).reverse = some (21,21,21) := by
  decide +kernel

theorem the_third_scope_scan_is_needed :
    let f : Sources := ([[(0,true),(1,true),(2,true)]],[],[])
    let body := payload ((Copies.compile f).relabel scrambled)
    let p := (scrambled 0,scrambled 3)
    let second := grow (body,grow (body,pairNames p))
    let suffix := scrambled (slotName 0 2 2)
    second.contains suffix = false ∧ (reach body p).contains suffix = true := by
  decide +kernel

theorem solves_renamed_selector_only :
    solve ((Copies.compile ([],[],[])).relabel scrambled).reverse = some true := by
  decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural
