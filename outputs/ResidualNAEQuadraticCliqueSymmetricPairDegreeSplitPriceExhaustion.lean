import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitPriceWitness
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitPriceObstruction

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open ClassCounts
open Iteration (Feasible)
open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 750000
attribute [local irreducible] ComputableInPolyTime

theorem highest_lock_mixed_screen (xs : List Nat) :
    hasMixedMismatch (Budget.normalize (hardInstance xs).1).2 (highestLockRoster xs) = true := by
  let input := padInput xs
  let m := fromPartition input
  have hi : 0 < (items input).length := (by decide : 0 < 7).trans_le (seven_items xs)
  have anchor : 0 ∈ vertices m := role_member input hi 0
  have room := local_room_inner input hi
  change 2*blockStart (items input) 0+8 < span m at room
  exact (has_mixed_mismatch_iff _ _).mpr
    (highest_price_mixed_witness (partition_proper input) anchor (by omega : 3 ≤ span m))

theorem model_price_local_checks {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2)
    (source : ∀ d ∈ m.1, 0 ≤ d.2) {v : Nat} (hv : v ∈ vertices m) (wide : 3 ≤ span m)
    {w : Int} (seen : w ∈ prices (Budget.normalize (output m).1).2) :
    let es := (Budget.normalize (output m).1).2
    let ps := matching es w
    rosterCheck ps = false ∨ hasMixedMismatch es ps = true := by
  by_cases eqWire : w = -2*strength m
  · subst w
    exact .inl (model_wire_price_roster_rejected proper hv wide)
  apply Or.inr
  by_cases eqInner : w = -4*strength m
  · subst w
    exact (has_mixed_mismatch_iff _ _).mpr (highest_price_mixed_witness proper hv wide)
  exact mixed_prices_screen (m := m) proper source seen eqWire eqInner

theorem all_prices_fail_local_checks (xs : List Nat) {w : Int} (seen : w ∈ prices (Budget.normalize (hardInstance xs).1).2) :
    let es := (Budget.normalize (hardInstance xs).1).2
    let ps := matching es w
    rosterCheck ps = false ∨ hasMixedMismatch es ps = true := by
  let input := padInput xs
  let m := fromPartition input
  have hi : 0 < (items input).length := (by decide : 0 < 7).trans_le (seven_items xs)
  have anchor : 0 ∈ vertices m := role_member input hi 0
  have room := local_room_inner input hi
  change 2*blockStart (items input) 0+8 < span m at room
  exact model_price_local_checks (m := m) (partition_proper input) (fun d hd => (fromPartition_positive input d hd).le)
    anchor (by omega) seen

theorem model_price_scan_declines {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2)
    (source : ∀ d ∈ m.1, 0 ≤ d.2) {v : Nat} (hv : v ∈ vertices m) (wide : 3 ≤ span m)
    (check : List Coupling → List Key → Bool) : recognizeWith check (output m).1 = none := by
  let e := Budget.normalize (output m).1
  change (prices e.2).findSome? (fun w => validateWith check e (matching e.2 w)) = none
  apply List.findSome?_eq_none_iff.mpr
  intro w seen
  rcases model_price_local_checks proper source hv wide seen with roster | mixed
  · change rosterCheck (matching e.2 w) = false at roster
    simp [validateWith,roster]
  · exact mixed_screen_declines check (e := e) (Fixed.normalize_canonical (output m).1) mixed

theorem model_forest_cascade_declines {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2)
    (source : ∀ d ∈ m.1, 0 ≤ d.2) {v : Nat} (hv : v ∈ vertices m) (wide : 3 ≤ span m) :
    TwoSum.Forest.recognizeWithForest (output m).1 = none := by
  have no := model_price_scan_declines proper source hv wide
  simp only [TwoSum.Forest.recognizeWithForest,TwoSum.Sparse.recognizeWithSparse,TwoSum.Match.recognizeWithMatching,
    TwoSum.Forest.recognizeForest,TwoSum.Sparse.recognizeSparse,TwoSum.Match.recognizeMatching,
    ExceptionSet.Joint.Uniform.recognizeUniform,no,Option.orElse_none]

theorem all_prices_decline_before_validator (xs : List Nat) (check : List Coupling → List Key → Bool) {w : Int}
    (seen : w ∈ prices (Budget.normalize (hardInstance xs).1).2) :
    let e := Budget.normalize (hardInstance xs).1
    validateWithMixedCheck check e (matching e.2 w) = none := by
  let e := Budget.normalize (hardInstance xs).1
  let ps := matching e.2 w
  change validateWithMixedCheck check e ps = none
  rcases all_prices_fail_local_checks xs seen with roster | mixed
  · change rosterCheck ps = false at roster
    simp [validateWithMixedCheck,roster]
  · change hasMixedMismatch e.2 ps = true at mixed
    simp [validateWithMixedCheck,mixed]

theorem price_scan_declines (xs : List Nat) (check : List Coupling → List Key → Bool) :
    recognizeWith check (hardInstance xs).1 = none := by
  let e := Budget.normalize (hardInstance xs).1
  change (prices e.2).findSome? (fun w => validateWith check e (matching e.2 w)) = none
  apply List.findSome?_eq_none_iff.mpr
  intro w seen
  rw [← validate_with_mixed_check_eq check (e := e) (Fixed.normalize_canonical (hardInstance xs).1)]
  exact all_prices_decline_before_validator xs check seen

theorem forest_cascade_declines (xs : List Nat) : TwoSum.Forest.recognizeWithForest (hardInstance xs).1 = none := by
  simp only [TwoSum.Forest.recognizeWithForest,TwoSum.Sparse.recognizeWithSparse,TwoSum.Match.recognizeWithMatching,
    TwoSum.Forest.recognizeForest,TwoSum.Sparse.recognizeSparse,TwoSum.Match.recognizeMatching,
    ExceptionSet.Joint.Uniform.recognizeUniform,price_scan_declines,Option.orElse_none]

theorem forest_cascade_opposite_controls :
    Feasible (hardInstance [1,1]).1 ∧ ¬Feasible (hardInstance [1]).1 ∧
      TwoSum.Forest.recognizeWithForest (hardInstance [1,1]).1 = none ∧
      TwoSum.Forest.recognizeWithForest (hardInstance [1]).1 = none := by
  obtain ⟨yes,no,_,_⟩ := hard_image_opposite_controls
  exact ⟨yes,no,forest_cascade_declines _,forest_cascade_declines _⟩

private theorem hard_energy_poly : ComputableInPolyTime (fun xs => (hardInstance xs).1) (encList encNat) encEnergy :=
  (fst encEnergy (encList encKey)).comp hard_instance_poly

theorem threeSAT_reduction_cascade_image : ∃ red : _ → Energy,
    ComputableInPolyTime red encCNF encEnergy ∧
      ∀ f, TwoSum.Forest.recognizeWithForest (red f) = none ∧ (f ∈ ThreeSAT ↔ Feasible (red f)) := by
  obtain ⟨part,cost,correct⟩ := Partition_npHard encCNF ThreeSAT ThreeSAT_npComplete.1
  exact ⟨(fun xs => (hardInstance xs).1) ∘ part,hard_energy_poly.comp cost,fun f =>
    ⟨forest_cascade_declines (part f),(correct f).trans (hard_instance_exact (part f)).symm⟩⟩

theorem P_eq_NP_of_declined_energy_solver (solve : Energy → Bool) (cost : ComputableInPolyTime solve encEnergy encBool)
    (correct : ∀ e, TwoSum.Forest.recognizeWithForest e = none → (solve e = true ↔ Feasible e))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply Partition_npComplete.P_eq_NP_of_mem_P _ enc
  exact ⟨solve ∘ (fun xs => (hardInstance xs).1),cost.comp hard_energy_poly,fun xs =>
    ((correct _ (forest_cascade_declines xs)).trans (hard_instance_exact xs)).symm⟩

#print axioms highest_lock_mixed_screen
#print axioms model_price_local_checks
#print axioms model_price_scan_declines
#print axioms model_forest_cascade_declines
#print axioms all_prices_fail_local_checks
#print axioms all_prices_decline_before_validator
#print axioms price_scan_declines
#print axioms forest_cascade_declines
#print axioms forest_cascade_opposite_controls
#print axioms threeSAT_reduction_cascade_image
#print axioms P_eq_NP_of_declined_energy_solver

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
