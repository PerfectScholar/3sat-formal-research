import ResidualPhaseBudgetResolutionNative
import ResidualPhaseBudgetResolutionCost

namespace CanonicalResidual.PhaseJoin.Neighbourhood.Budget.Fixture

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

private def literalBits (l : Literal Nat) : Nat := 4 * l.1.size + 5

def measure (f : CNF Nat) : Nat :=
  (f.map fun r => 2 * (r.map literalBits).sum + 1).sum

theorem measure_exact (f : CNF Nat) : measure f = (encCNF f).length := by
  have lit (l : Literal Nat) : literalBits l = 2 * (encLit l).length + 1 := by
    simp only [literalBits,encLit,BatchBinary.encLit,length_encPair,encBool_apply,List.length_singleton,
      encNat_apply,← Nat.size_eq_bits_len]
    omega
  have row (r : Clause Nat) : (r.map literalBits).sum = (encRow r).length := by
    change (r.map literalBits).sum = (encList encLit r).length
    rw [length_encList]
    exact congrArg List.sum (List.map_congr_left fun l _ => lit l)
  change measure f = (encList encRow f).length
  rw [length_encList]
  exact congrArg List.sum (List.map_congr_left fun r _ => by rw [row])

private def overlapping : CNF Nat := [
  [(12,true),(8,true),(9,true)], [(12,true),(10,true),(11,true)],
  [(12,false),(8,true),(10,true)], [(12,false),(9,true),(11,true)],
  [(8,false),(9,false),(10,false)], [(8,false),(9,false),(11,false)],
  [(8,false),(10,false),(11,false)], [(9,false),(10,false),(11,false)]]

theorem overlap_enables_pivot :
    Sparse.pick (ofCNF overlapping) = none ∧ admissible (ofCNF overlapping,12) = true ∧
      (encCNF (BoundedPivot.output (overlapping,12))).length = (encCNF overlapping).length := by
  have charged : measure (BoundedPivot.output (overlapping,12)) = measure overlapping := by decide +kernel
  have equal : (encCNF (BoundedPivot.output (overlapping,12))).length = (encCNF overlapping).length := by
    simpa only [measure_exact] using charged
  exact ⟨by decide +kernel,admissible_ofCNF.mpr equal.le,equal⟩

theorem overlap_progress :
    (Sparse.leftNames (prepare (ofCNF overlapping))).length <
      (Sparse.leftNames (Sparse.prepare (ofCNF overlapping))).length := by
  let s := ofCNF overlapping
  have idle (n : Nat) : Sparse.reduce^[n] s = s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [Sparse.reduce,s,overlap_enables_pivot.1]
  have before : Sparse.prepare s = s := idle _
  change (Sparse.leftNames (saturate (Sparse.prepare s))).length < (Sparse.leftNames (Sparse.prepare s)).length
  rw [before]
  cases h : pick s with
  | none =>
    have live : 12 ∈ Sparse.leftNames s := by decide +kernel
    have blocked : admissible (s,12) = false := (pick_none (s := s)).mp h 12 live
    have ok : admissible (s,12) = true := overlap_enables_pivot.2.1
    have contradiction : true = false := ok.symm.trans blocked
    cases contradiction
  | some v => exact saturate_progress h

def cyclic : CNF Nat := (List.range 7).flatMap fun i => (List.range 4).map fun t =>
  let sign := t < 2
  [(32+i,decide sign),(39+((i+t)%7),decide sign),(46+((i+2*t)%7),decide sign)]

private def clean (f : CNF Nat) : Bool :=
  let names := f.map fun r => r.map Prod.fst
  let supports := names.map fun row => (List.range 21).filter fun i => row.contains (32+i)
  supports == supports.dedup && names.all fun row => row == row.dedup

theorem cyclic_input_bits : (encCNF cyclic).length = 4900 := by
  rw [← measure_exact]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 60000 in
theorem cyclic_growth : cyclic.length = 28 ∧ (Sparse.leftNames (ofCNF cyclic)).length = 21 ∧
    ((Sparse.leftNames (ofCNF cyclic)).all fun v =>
      decide ((encCNF (BoundedPivot.output (cyclic,v))).length = (encCNF cyclic).length + 232)) = true := by
  have charged : cyclic.length = 28 ∧ (Sparse.leftNames (ofCNF cyclic)).length = 21 ∧
      ((Sparse.leftNames (ofCNF cyclic)).all fun v =>
        decide (measure (BoundedPivot.output (cyclic,v)) = measure cyclic + 232)) = true := by decide +kernel
  simpa only [measure_exact] using charged

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 60000 in
theorem cyclic_outputs_clean : clean cyclic = true ∧
    ((Sparse.leftNames (ofCNF cyclic)).all fun v => clean (BoundedPivot.output (cyclic,v))) = true := by
  decide +kernel

theorem cyclic_no_budget_pivot : pick (ofCNF cyclic) = none := by
  apply pick_none.mpr
  intro v hv
  have grows := of_decide_eq_true (List.all_eq_true.mp cyclic_growth.2.2 v hv)
  apply Bool.eq_false_iff.mpr
  intro ok
  have small := admissible_ofCNF.mp ok
  rw [grows] at small
  omega

theorem cyclic_unchanged : prepare (ofCNF cyclic) = ofCNF cyclic :=
  prepare_eq_self_of_none cyclic_no_budget_pivot

end CanonicalResidual.PhaseJoin.Neighbourhood.Budget.Fixture

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Budget.Fixture.overlap_enables_pivot
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Budget.Fixture.overlap_progress
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Budget.Fixture.cyclic_no_budget_pivot
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Budget.Fixture.cyclic_unchanged
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Budget.Fixture.cyclic_outputs_clean
