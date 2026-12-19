import FixedScopeHardness

/-! Padding chosen from the input defeats a logarithmic cap measured on the output. -/
namespace ScopePadding

open Cslib.Logic.PL DistinctSupports SupportBlindReduction

theorem fence_length_le (cap : Nat) : (fence cap).length ≤ fenceSize cap * fenceSize cap := by
  have all (q : Nat) :
      ((List.range q).flatMap fun b => (List.range (b - 1)).map fun i => triple (i + 1) b).length
        ≤ q * q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
      exact (Nat.add_le_add ih (Nat.sub_le q 1)).trans (by nlinarith)
  exact all (fenceSize cap)

def logPad (f : CNF Nat) : CNF Nat := pad (f.length + 16) f

private theorem logPad_size (f : CNF Nat) (shape : DistinctThree f) :
    (logPad f).length ≤ 5 * (f.length + 26) * (f.length + 26) := by
  let cap := f.length + 16
  let q := fenceSize cap
  have qEq : q = f.length + 26 := by rfl
  have mLe : f.length ≤ q := by rw [qEq]; omega
  have square : f.length ≤ q * q :=
    mLe.trans (Nat.le_mul_of_pos_right q (by rw [qEq]; omega))
  have vars : f.numVars ≤ 3 * q :=
    (CNF.numVars_le_mul_length (fun c hc => (shape.1 c hc).1.le)).trans (Nat.mul_le_mul_left 3 mLe)
  change (pad cap f).length ≤ _
  rw [pad_clause_count, ← qEq]
  calc
    _ ≤ q * q + (3 * q) * q + q * q :=
      Nat.add_le_add (Nat.add_le_add square (Nat.mul_le_mul vars (Nat.sub_le q 1))) (fence_length_le cap)
    _ = 5 * q * q := by ring

private theorem square_fits (m : Nat) : 20 * (m + 26) * (m + 26) ≤ 2 ^ (m + 16) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have doubles : 20 * (m + 1 + 26) * (m + 1 + 26) ≤ (20 * (m + 26) * (m + 26)) * 2 := by
      nlinarith [Nat.zero_le (m * m)]
    calc
      _ ≤ (20 * (m + 26) * (m + 26)) * 2 := doubles
      _ ≤ 2 ^ (m + 16) * 2 := Nat.mul_le_mul_right 2 ih
      _ = 2 ^ (m + 16 + 1) := (Nat.pow_succ 2 (m + 16)).symm
      _ = 2 ^ (m + 1 + 16) := rfl

theorem four_logPad_le_pow (f : CNF Nat) (shape : DistinctThree f) :
    4 * (logPad f).length ≤ 2 ^ (f.length + 16) := by
  calc
    _ ≤ 4 * (5 * (f.length + 26) * (f.length + 26)) :=
      Nat.mul_le_mul_left 4 (logPad_size f shape)
    _ = 20 * (f.length + 26) * (f.length + 26) := by ring
    _ ≤ _ := square_fits f.length

theorem output_cap (f : CNF Nat) (shape : DistinctThree f) :
    (logPad f).length.log2 ≤ f.length + 16 := by
  have upper := four_logPad_le_pow f shape
  by_cases empty : (logPad f).length = 0
  · simp [empty]
  have strict : (logPad f).length < 2 ^ (f.length + 16 + 1) := by
    rw [Nat.pow_succ]
    have positive : 0 < 2 ^ (f.length + 16) := Nat.pow_pos (by decide)
    omega
  have low := (Nat.log2_lt empty).mpr strict
  omega

def LogJointFixed (f : CNF Nat) : Prop := JointFixed f.length.log2 f

theorem logPad_fixed (f : CNF Nat) (shape : DistinctThree f) : LogJointFixed (logPad f) := by
  have cap := output_cap f shape
  exact ⟨pad_shape _ _ shape, anchored_fixed_below _ _ cap f, degree_fixed_below _ _ cap f shape,
    affine_fixed _ _ shape⟩

def logReduce (f : CNF Nat) : CNF Nat := logPad (reduceThreeSAT f)

theorem logReduce_fixed (f : CNF Nat) : LogJointFixed (logReduce f) :=
  logPad_fixed _ (reduceThreeSAT_shape f)

theorem logReduce_correct (f : CNF Nat) : (logReduce f).Satisfiable ↔ f ∈ Cslib.Complexity.ThreeSAT :=
  reduce_correct ((reduceThreeSAT f).length + 16) f

/-- The structural pair budget at the tested logarithmic cap is an explicit polynomial. -/
theorem log_pair_budget (f : CNF Nat) (fuel : Nat) (width : ∀ c ∈ f, c.length ≤ 3) :
    AnchorCoreReduction.accumulatedBudget f.length.log2 fuel f
      ≤ (f.length + 1) * (9 * f.length * (f.length * f.length)) := by
  have coarse := AnchorCoreReduction.accumulatedBudget_le f.length.log2 fuel f width
  by_cases empty : f.length = 0
  · simpa only [empty, Nat.mul_zero, Nat.zero_mul] using coarse
  have expLe := Nat.log2_self_le empty
  have square : 4 ^ f.length.log2 ≤ f.length * f.length := by
    rw [show (4 : Nat) = 2 * 2 by rfl, Nat.mul_pow]
    exact Nat.mul_le_mul expLe expLe
  exact coarse.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ square))

end ScopePadding

#print axioms ScopePadding.output_cap
#print axioms ScopePadding.logReduce_fixed
#print axioms ScopePadding.logReduce_correct
#print axioms ScopePadding.log_pair_budget
