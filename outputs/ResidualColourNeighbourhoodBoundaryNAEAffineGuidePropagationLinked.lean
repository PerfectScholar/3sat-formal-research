import ResidualColourNeighbourhoodBoundaryNAEAffineGuidePropagation
import ResidualColourNeighbourhoodBoundaryNAEAffineGuideRankLower

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.Propagation

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board)
open PhaseJoin.AffineClauseLearning (pin pin_exact)
open RankSearch (System Assignment Eqn feasiblePin samePin same_pin_exact representatives
  append_holds cons_holds linked triple tie leftName rightName liftBits pins linked_chart
  lift_left lift_right linked_upper)

set_option maxRecDepth 21500
set_option maxHeartbeats 8500000

private theorem linked_rows {n i : Nat} (hi : i < n) : triple i ∈ linked n ∧ tie i ∈ linked n :=
  ⟨List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩,
   List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩⟩

private theorem pair_agrees {n i : Nat} (hi : i < n) {a : Assignment}
    (model : (chart (linked n)).Holds a) : a (leftName i) = a (rightName i) := by
  have mixed : Mix a (tie i) := (binary_chart ..).mp (model _ (List.mem_map_of_mem (linked_rows hi).2))
  cases l : a (leftName i) <;> cases r : a (rightName i) <;>
    simp_all [tie,Mix,Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem root_off {n i : Nat} (hi : i < n) {a : Assignment}
    (model : (chart (linked n)).Holds a) : a 0 = false := by
  have even : a (leftName i) + a (rightName i) + a 0 = false :=
    (ternary_chart a (leftName i,true) (rightName i,true) (0,true)).mp
      (model _ (List.mem_map_of_mem (linked_rows hi).1))
  rw [pair_agrees hi model] at even
  cases l : a (rightName i) <;> simpa [l,Bool.add_eq_xor] using even

private theorem left_feasible (n i : Nat) : feasiblePin (chart (linked n)) (leftName i,true) = true := by
  apply (XORSAT.solve_eq_true_iff _).mpr
  refine ⟨liftBits (fun _ => true),(cons_holds ..).mpr ⟨?_,linked_chart n _⟩⟩
  apply (pin_exact ..).mpr
  change liftBits (fun _ => true) (leftName i) = true
  exact lift_left _ i

private theorem right_feasible (n i : Nat) : feasiblePin (chart (linked n)) (rightName i,true) = true := by
  apply (XORSAT.solve_eq_true_iff _).mpr
  refine ⟨liftBits (fun _ => true),(cons_holds ..).mpr ⟨?_,linked_chart n _⟩⟩
  apply (pin_exact ..).mpr
  change liftBits (fun _ => true) (rightName i) = true
  exact lift_right _ i

private theorem root_infeasible {n i : Nat} (hi : i < n) :
    feasiblePin (chart (linked n)) (0,true) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro yes
  obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp yes
  obtain ⟨one,base⟩ := (cons_holds ..).mp model
  have on : a 0 = true := (pin_exact (0,true) a).mp one
  rw [root_off hi base] at on
  contradiction

theorem linked_unit {n i : Nat} (hi : i < n) :
    unit (chart (linked n)) (triple i) = some (pin (leftName i,true)) := by
  have width : ((triple i).length == 3) = true := rfl
  have found : (chart (linked n)).contains (rowEquation (triple i)) = true :=
    List.contains_iff_mem.mpr (List.mem_map_of_mem (linked_rows hi).1)
  have equal : samePin (chart (linked n)) (rightName i,true) (leftName i,true) = true :=
    (same_pin_exact ..).mpr (fun a model => (pair_agrees hi model).symm)
  have same : representatives (chart (linked n)) (triple i) = [(leftName i,true)] := by
    simp only [representatives,triple,List.take_succ_cons,List.take_zero,List.filter_cons,List.filter_nil,
      left_feasible,right_feasible,root_infeasible hi,ite_true]
    rw [List.eraseDupsBy_cons]
    simp [equal]
  have guard := Bool.and_eq_true_iff.mpr ⟨width,found⟩
  rw [unit,ite_eq_left guard,same]

private theorem linked_triple_untrimmed {n i : Nat} (hi : i < n) :
    triple i ∈ (AffineSubsumption.trim (init (linked n))).2 := by
  have raw := (linked_rows hi).1
  apply List.mem_filter.mpr
  refine ⟨raw,?_⟩
  have excluded : AffineSubsumption.discharged (chart (linked n))
      (AffineSubsumption.report (init (linked n))) (triple i) ≠ true := by
    intro all
    have bit := (AffineSubsumption.discharged_exact (init (linked n)) raw).mp all
      (liftBits fun _ => false) (linked_chart n _)
    simp [Mix,triple,Clause.eval_cons,Clause.eval_nil,Literal.eval,liftBits] at bit
  change (!AffineSubsumption.discharged (chart (linked n))
    (AffineSubsumption.report (init (linked n))) (triple i)) = true
  rw [Bool.eq_false_of_not_eq_true excluded]
  rfl

theorem linked_batch_contains_pins (n : Nat) : pins n ⊆ batch (AffineSubsumption.trim (init (linked n))) := by
  intro e used
  obtain ⟨i,index,rfl⟩ := List.mem_map.mp used
  have hi := List.mem_range.mp index
  exact List.mem_filterMap.mpr ⟨triple i,linked_triple_untrimmed hi,linked_unit hi⟩

theorem linked_one_round_empty (n : Nat) : (round (init (linked n))).2 = [] := by
  let seed := init (linked n)
  let t := AffineSubsumption.trim seed
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r listed
  obtain ⟨inside,kept⟩ := List.mem_filter.mp (show r ∈ t.2.filter
    (fun r => !(AffineSubsumption.discharged (addBatch t).1 (AffineSubsumption.report (addBatch t)) r)) from listed)
  have discharged := (AffineSubsumption.discharged_exact (addBatch t) inside).mpr (fun a model => by
    obtain ⟨batchModel,chartModel⟩ := (append_holds ..).mp model
    have pinModel : (pins n).Holds a := fun _ seen => batchModel _ (linked_batch_contains_pins n seen)
    have all := (linked_upper n).2 a ((append_holds ..).mpr ⟨pinModel,chartModel⟩)
    exact (models_iff ..).mp all r ((AffineSubsumption.trim_raw_sublist seed).subset inside))
  simp [discharged] at kept

private theorem empty_raw_fixed {s : Board} (empty : s.2 = []) : round s = s := by
  rcases s with ⟨base,raw⟩
  change raw = [] at empty
  subst raw
  rfl

theorem linked_accepts_unbounded (n : Nat) : accepts (linked n) = true := by
  cases n with
  | zero => rfl
  | succ n =>
    let seed := init (linked (n+1))
    have empty : (round seed).2 = [] := linked_one_round_empty _
    have pass : close seed = round seed := by
      have positive : 0 < seed.2.length := List.length_pos_of_mem (linked_rows (n := n+1) (i := 0) (by omega)).1
      obtain ⟨i,len⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : seed.2.length ≠ 0)
      unfold close
      rw [len,Function.iterate_succ_apply,Function.iterate_fixed (empty_raw_fixed empty)]
    obtain ⟨⟨a,model⟩,each⟩ := linked_upper (n+1)
    have base := ((append_holds ..).mp model).2
    have yes := each a model
    have solved := (round_exact seed a).mpr ⟨base,yes⟩
    unfold accepts
    rw [show init (linked (n+1)) = seed from rfl,pass]
    apply (reported_exact _).mpr
    refine ⟨⟨a,solved.1⟩,fun _ _ => ?_⟩
    rw [empty]
    rfl

#print axioms linked_unit
#print axioms linked_batch_contains_pins
#print axioms linked_one_round_empty
#print axioms linked_accepts_unbounded

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.Propagation
