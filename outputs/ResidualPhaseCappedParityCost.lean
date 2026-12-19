import ResidualPhaseCappedParityLower
import Mathlib.Analysis.SpecificLimits.Normed

namespace CanonicalResidual.PhaseJoin.Neighbourhood.Cap.ParityLower

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

private theorem sum_bound {α : Type} (xs : List α) (cost : α → Nat) (max : Nat)
    (each : ∀ x ∈ xs, cost x ≤ max) : (xs.map cost).sum ≤ xs.length * max := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := each x List.mem_cons_self
    have later := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul xs.length max]
    omega

private theorem name_bound (d : Nat) (x : PolarityProjection.ChainVariable d) : name d x ≤ 2*d := by
  cases x with
  | inl i => have lt := i.isLt; change i.val ≤ 2*d; omega
  | inr j => have lt := j.isLt; change d+j.val ≤ 2*d; omega

private theorem lit_bound (d : Nat) (l : Literal Nat) (small : l.1 ≤ 2*d) :
    2 * (BatchBinary.encLit l).length + 1 ≤ 8*d+9 := by
  have nameSize : (encNat l.1).length ≤ 2*d+1 := by
    rw [encNat_apply,Nat.size_eq_bits_len,Nat.size_le]
    exact lt_trans (by omega : l.1 < 2*d+1) Nat.lt_two_pow_self
  simp only [BatchBinary.encLit,length_encPair,encBool_apply,List.length_singleton]
  omega

theorem input_clause_count (d : Nat) : (numbered d).length = 4*d+2 := by
  simpa only [numbered,CNF.relabel,List.length_map] using PolarityProjection.parity3CNF_count d

theorem input_width (d : Nat) {r : Clause Nat} (hr : r ∈ numbered d) : r.length ≤ 3 := by
  obtain ⟨source,hs,rfl⟩ := List.mem_map.mp hr
  simpa only [Clause.relabel,List.length_map] using PolarityProjection.parity3CNF_width d source hs

theorem input_cnf_bits (d : Nat) : (encCNF (numbered d)).length ≤ (4*d+2)*(48*d+55) := by
  have row (r : Clause Nat) (hr : r ∈ numbered d) : (BatchBinary.encRow r).length ≤ 3*(8*d+9) := by
    change (encList BatchBinary.encLit r).length ≤ _
    rw [length_encList]
    apply (sum_bound r (fun l => 2 * (BatchBinary.encLit l).length + 1) (8*d+9) ?_).trans
      (Nat.mul_le_mul_right _ (input_width d hr))
    intro l hl
    obtain ⟨source,_,eq⟩ := List.mem_map.mp hr
    have hl' : l ∈ source.relabel (name d) := eq.symm ▸ hl
    obtain ⟨literal,_,rfl⟩ := List.mem_map.mp hl'
    exact lit_bound d _ (name_bound d literal.1)
  change (encList BatchBinary.encRow (numbered d)).length ≤ _
  rw [length_encList]
  have bound := sum_bound (numbered d) (fun r => 2*(BatchBinary.encRow r).length+1) (48*d+55)
  rw [← input_clause_count d]
  exact bound fun r hr => by have h := row r hr; omega

def inputLimit (d : Nat) : Nat := 8 * ((4*d+2)*(48*d+55)) + 12

theorem input_bits (d : Nat) : (encSplit (Budget.ofCNF (numbered d))).length ≤ inputLimit d := by
  have total := Budget.resource_ofCNF (numbered d)
  have empty : (encCNF ([] : CNF Nat)).length = 0 := rfl
  change (encSplit (Budget.ofCNF (numbered d))).length +
    8 * (leftCount (Budget.ofCNF (numbered d)) * (encCNF ([] : CNF Nat)).length) = _ at total
  simp only [empty,Nat.mul_zero,Nat.add_zero] at total
  rw [total,inputLimit]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 8 (input_cnf_bits d)) 12

theorem concrete_cap_refuses (order : List Nat) (scope : ∀ v, v ∈ order ↔ v ∈ hidden 129) :
    checked (allowance (Budget.ofCNF (numbered 129))) (Budget.ofCNF (numbered 129)) order = none := by
  let s := Budget.ofCNF (numbered 129)
  change checked (allowance s) s order = none
  have mayStart : Sparse.resource s ≤ allowance s := Nat.le_add_right ..
  have input : (encSplit s).length ≤ inputLimit 129 := input_bits 129
  have limit : allowance s ≤ 2 * inputLimit 129 + 8 * (inputLimit 129 * inputLimit 129) :=
    (allowance_bound s).trans (Nat.add_le_add (Nat.mul_le_mul_left _ input)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul input input)))
  have insufficient : 2 * inputLimit 129 + 8 * (inputLimit 129 * inputLimit 129) < 8 * 2^128 + 12 := by decide +kernel
  exact checked_refuses 128 (allowance s) order scope mayStart (limit.trans_lt insufficient)

open Filter Topology in
private theorem eventual_pow (factor degree : Nat) :
    ∀ᶠ n : Nat in atTop, factor * n^degree < 2^n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt degree (r := 2) (by norm_num)
  have lim' : Tendsto (fun n : Nat => (factor : ℝ) * ((n : ℝ)^degree / 2^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using lim.const_mul (factor : ℝ)
  have under := (tendsto_order.1 lim').2 (1 : ℝ) (by norm_num)
  filter_upwards [under] with n hn
  have h : ((factor : ℝ) * (n : ℝ)^degree) / 2^n < 1 := by simpa only [mul_div_assoc] using hn
  have grew := (div_lt_one (by positivity : (0 : ℝ) < 2^n)).mp h
  exact_mod_cast grew

private theorem polynomial_input (n : Nat) (positive : 1 ≤ n) : inputLimit (n+1) + 1 ≤ 13000 * n^2 := by
  have clauses : 4*(n+1)+2 ≤ 10*n := by omega
  have one : 48*(n+1)+55 ≤ 151*n := by omega
  have mass := Nat.mul_le_mul clauses one
  have bounded : inputLimit (n+1)+1 ≤ 8 * ((10*n)*(151*n)) + 13 := by unfold inputLimit; omega
  have square : 1 ≤ n*n := Nat.mul_le_mul positive positive
  exact bounded.trans (by nlinarith)

open Filter in
theorem every_polynomial_cap_refuses (factor degree : Nat) : ∀ᶠ n : Nat in atTop,
    ∀ limit : Nat, ∀ order : List Nat, (∀ v, v ∈ order ↔ v ∈ hidden (n+1)) →
      Sparse.resource (Budget.ofCNF (numbered (n+1))) ≤ limit →
      limit ≤ factor * ((encSplit (Budget.ofCNF (numbered (n+1)))).length + 1)^degree →
      checked limit (Budget.ofCNF (numbered (n+1))) order = none := by
  filter_upwards [eventually_ge_atTop 1, eventual_pow (factor * 13000^degree) (2*degree)] with n positive exp
  intro limit order scope initial h
  have le := (Nat.add_le_add_right (input_bits (n+1)) 1).trans (polynomial_input n positive)
  have limit' := h.trans (Nat.mul_le_mul_left factor (Nat.pow_le_pow_left le degree))
  rw [mul_pow,← pow_mul,← Nat.mul_assoc] at limit'
  have below := limit'.trans_lt exp
  exact checked_refuses n limit order scope initial (by omega)

end CanonicalResidual.PhaseJoin.Neighbourhood.Cap.ParityLower

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Cap.ParityLower.input_bits
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Cap.ParityLower.concrete_cap_refuses
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Cap.ParityLower.every_polynomial_cap_refuses
