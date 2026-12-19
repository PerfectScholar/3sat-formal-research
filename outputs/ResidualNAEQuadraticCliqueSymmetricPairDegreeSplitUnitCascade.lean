import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitSpineCharge
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitPriceOne
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitPriceExhaustion
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines

open ClassCounts Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open DensePairs.SoftLock.PairBand (endpoints)
open Iteration (Feasible)

set_option maxHeartbeats 2100000

private theorem charged_spine_position {ts : List UnitTerm} {u : Nat} (nz : chargeAt (unitModel ts).1 u ≠ 0) :
    ∃ (i : Fin (2*ts.length)) (j : Nat), j < width (2*ts.length) ∧ u = address i j := by
  obtain ⟨d,seen,rfl⟩ := charged_vertex nz
  rcases List.mem_append.mp seen with term | glue
  · obtain ⟨i,_,one⟩ := List.mem_flatMap.mp term
    cases h : ts[i.val] <;> simp [terminalDiagonals,h] at one
    subst d
    exact ⟨port i false,_,by unfold width; omega,rfl⟩
  · obtain ⟨p,hp,here⟩ := List.mem_flatMap.mp glue
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at here
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    have good := event_valid he
    cases e with
    | wire i j =>
      change j+1 < width (2*ts.length) at good
      rcases here with rfl | rfl
      · exact ⟨i,j,by omega,rfl⟩
      · exact ⟨i,j+1,good,rfl⟩
    | contact i j =>
      rcases here with rfl | rfl
      · exact ⟨i,2*j.val+2,left_room j,rfl⟩
      · exact ⟨j,2*i.val+3,right_room good.1,rfl⟩

private theorem internal_price {ts : List UnitTerm} {r : Coupling} (used : r ∈ spineRows ts)
    (negative : r.2 < 0) (off : r.2 ≠ -4) (one : r.2 ≠ -1) : r.1.1/2 = r.1.2/2 := by
  by_contra cross
  exact (cross_price_view used cross negative).elim off (fun h => one h.1)

private theorem unselected_internal_outside {ts : List UnitTerm} {w : Int}
    (negative : w < 0) (off : w ≠ -4) (one : w ≠ -1) {u : Nat}
    (no : pairOf u ∉ matching (spineRows ts) w) : 2*u ∉ endpoints (matching (spineRows ts) w) := by
  intro hit
  obtain ⟨p,hp,ends⟩ := List.mem_flatMap.mp hit
  have inside := mem_matching.mp hp
  have same := internal_price (r := (p,w)) inside negative off one
  change p.1/2 = p.2/2 at same
  have select := (spine_internal_view inside same).1
  change p = pairOf (p.1/2) at select
  have side : 2*u = p.1 ∨ 2*u = p.2 := by
    simpa only [List.mem_cons,List.mem_nil_iff,or_false] using ends
  have sameOwner : u = p.1/2 := by
    rcases side with a | b <;> omega
  rw [← sameOwner] at select
  exact no (select ▸ hp)

private theorem wire_mixed {ts : List UnitTerm} {i : Fin (2*ts.length)} {j : Nat}
    (room : j+1 < width (2*ts.length)) :
    let a := address i j
    let b := address i (j+1)
    TwoClasses.lookupWeight (spineRows ts) (2*a) (2*b) ≠
      TwoClasses.lookupWeight (spineRows ts) (2*a+1) (2*b) := by
  let a := address i j
  let b := address i (j+1)
  have inc : a+1 = b := by simp [a,b,address,Nat.add_assoc]
  have edge0 : edge (2*a) (2*b) = (2*a,2*b) := ite_eq_left (by omega)
  have edge1 : edge (2*a+1) (2*b) = (2*a+1,2*b) := ite_eq_left (by omega)
  have r0 : (edge (2*a) (2*b),(-4 : Int)) ∈ spineRows ts := by
    rw [edge0]
    simpa only [Bool.false_eq_true,ite_true,ite_false,add_zero] using spine_wire_raw (i := i) room false false
  have r1 : (edge (2*a+1) (2*b),(4 : Int)) ∈ spineRows ts := by
    rw [edge1]
    simpa only [Bool.false_eq_true,ite_true,ite_false,Bool.true_eq_false,add_zero] using
      spine_wire_raw (i := i) room true false
  change TwoClasses.lookupWeight (spineRows ts) (2*a) (2*b) ≠ TwoClasses.lookupWeight (spineRows ts) (2*a+1) (2*b)
  rw [spine_lookup_row r0,spine_lookup_row r1]
  decide

theorem other_price_mismatch {ts : List UnitTerm} {w : Int} (negative : w < 0) (off : w ≠ -4) (one : w ≠ -1)
    {p : Key} (present : (p,w) ∈ spineRows ts) :
    hasMixedMismatch (spineRows ts) (matching (spineRows ts) w) = true := by
  have within := internal_price present negative off one
  obtain ⟨key,read⟩ := spine_internal_view present within
  let u := p.1/2
  have nz : chargeAt (unitModel ts).1 u ≠ 0 := by
    intro h
    change w = -2*chargeAt (unitModel ts).1 u at read
    rw [h] at read
    omega
  obtain ⟨i,j,room,hu⟩ := charged_spine_position nz
  let ps := matching (spineRows ts) w
  let last := width (2*ts.length)-1
  have start : pairOf (address i j) ∈ ps := by
    have hp : p ∈ ps := mem_matching.mpr present
    change p = pairOf u at key
    rwa [key,hu] at hp
  by_contra no
  have noStep (k : Nat) (room : k+1 < width (2*ts.length)) (inRoster : pairOf (address i k) ∈ ps) :
      pairOf (address i (k+1)) ∈ ps := by
    by_contra missed
    have outsider := unselected_internal_outside negative off one missed
    apply no
    exact (has_mixed_mismatch_iff _ _).mpr
      ⟨pairOf (address i k),inRoster,2*address i (k+1),outsider,wire_mixed (i := i) room⟩
  have continuation (k : Nat) (lower : j ≤ k) (upper : k ≤ last) :
      pairOf (address i k) ∈ ps := by
    induction k, lower using Nat.le_induction with
    | base => exact start
    | succ k hk ih =>
      exact noStep k (by dsimp only [last] at upper; omega) (ih (by omega))
  have lastSelected := continuation last (by dsimp only [last]; omega) (by rfl)
  have lastRow : (pairOf (address i last),w) ∈ spineRows ts := mem_matching.mp lastSelected
  have same : (pairOf (address i last)).1/2 = (pairOf (address i last)).2/2 := by
    simp only [pairOf]
    omega
  have readLast := (spine_internal_view lastRow same).2
  change w = -2*chargeAt (unitModel ts).1 ((2*address i last)/2) at readLast
  rw [show 2*address i last/2 = address i last by omega,last_spine_charge] at readLast
  exact off readLast

theorem wire_price_overlap (ts : List UnitTerm) (nonempty : 0 < ts.length) :
    rosterCheck (matching (spineRows ts) (-4)) = false := by
  let i : Fin (2*ts.length) := ⟨0,by omega⟩
  let a := 2*address i 0
  let b := 2*address i 1
  let c := 2*address i 2
  have first : (a,b) ∈ matching (spineRows ts) (-4) := by
    apply mem_matching.mpr
    simpa only [a,b,Bool.false_eq_true,ite_false,ite_true,add_zero] using
      spine_wire_raw (i := i) (slot := 0) (by unfold width; omega) false false
  have second : (b,c) ∈ matching (spineRows ts) (-4) := by
    apply mem_matching.mpr
    simpa only [b,c,Bool.false_eq_true,ite_false,ite_true,add_zero] using
      spine_wire_raw (i := i) (slot := 1) (by unfold width; omega) false false
  exact roster_overlap_declines (by simp [a,b,address]) first second

theorem spine_price_scan_declines (ts : List UnitTerm) (check : List Coupling → List Key → Bool) :
    recognizeWith check (spineEnergy ts) = none := by
  cases ts with
  | nil => rfl
  | cons head tail =>
    let ts := head::tail
    have nonempty : 0 < ts.length := by simp [ts]
    change (prices (spineRows ts)).findSome? (fun w => validateWith check (Budget.normalize (spineEnergy ts))
      (matching (spineRows ts) w)) = none
    apply List.findSome?_eq_none_iff.mpr
    intro w seen
    by_cases wire : w = -4
    · subst w
      unfold validateWith
      rw [wire_price_overlap ts nonempty]
      rfl
    have owner := seen
    rw [prices,List.mem_eraseDups] at owner
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp owner
    obtain ⟨present,sign⟩ := List.mem_filter.mp hr
    have negative := of_decide_eq_true sign
    by_cases one : r.2 = -1
    · have mismatch := minus_one_price_mismatch present one
      rw [one]
      exact mixed_screen_declines check (Fixed.normalize_canonical (spineEnergy ts)) mismatch
    · exact mixed_screen_declines check (Fixed.normalize_canonical (spineEnergy ts))
        (other_price_mismatch negative wire one (show (r.1,r.2) ∈ spineRows ts from present))

theorem spine_forest_cascade_declines (ts : List UnitTerm) :
    TwoSum.Forest.recognizeWithForest (spineEnergy ts) = none := by
  simp only [TwoSum.Forest.recognizeWithForest,TwoSum.Sparse.recognizeWithSparse,TwoSum.Match.recognizeWithMatching,
    TwoSum.Forest.recognizeForest,TwoSum.Sparse.recognizeSparse,TwoSum.Match.recognizeMatching,
    ExceptionSet.Joint.Uniform.recognizeUniform,spine_price_scan_declines,Option.orElse_none]

theorem unit_formula_cascade_declines (f : CNF Nat) :
    TwoSum.Forest.recognizeWithForest (unitFormulaFrame f).1 = none :=
  spine_forest_cascade_declines (unitTerms (activateEnergy (Budget.normalize (Residual.source f).2)))

theorem low_coefficient_declined_hard :
    NPHard Activation.encFrame {q | Native.LowCoefficientFrame q ∧ TwoSum.Forest.recognizeWithForest q.1 = none ∧ Feasible q.1} := by
  apply NAEEUThreeSAT_npHard.trans
  refine ⟨unitFormulaFrame,Native.unit_formula_frame_poly,fun f => ?_⟩
  exact (unit_formula_frame_exact f).symm.trans
    ⟨fun sat => ⟨Native.unit_formula_low_coefficients f,unit_formula_cascade_declines f,sat⟩,fun h => h.2.2⟩

theorem P_eq_NP_of_declined_low_coefficient_solver (solve : (Energy × List Key) → Bool)
    (cost : ComputableInPolyTime solve Activation.encFrame encBool)
    (correct : ∀ q, Native.LowCoefficientFrame q → TwoSum.Forest.recognizeWithForest q.1 = none →
      (solve q = true ↔ Feasible q.1))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  exact ⟨solve ∘ unitFormulaFrame,cost.comp Native.unit_formula_frame_poly,fun f =>
    ((correct _ (Native.unit_formula_low_coefficients f) (unit_formula_cascade_declines f)).trans
      (unit_formula_frame_exact f)).symm⟩

theorem declined_fixed_weight_controls :
    Feasible (unitFrame (pairedModel (-3))).1 ∧ ¬Feasible (unitFrame (pairedModel (-2))).1 ∧
      TwoSum.Forest.recognizeWithForest (unitFrame (pairedModel (-3))).1 = none ∧
      TwoSum.Forest.recognizeWithForest (unitFrame (pairedModel (-2))).1 = none :=
  ⟨opposite_unit_frames.1,opposite_unit_frames.2,spine_forest_cascade_declines _,spine_forest_cascade_declines _⟩

#print axioms other_price_mismatch
#print axioms wire_price_overlap
#print axioms spine_price_scan_declines
#print axioms spine_forest_cascade_declines
#print axioms low_coefficient_declined_hard
#print axioms P_eq_NP_of_declined_low_coefficient_solver
#print axioms declined_fixed_weight_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines
