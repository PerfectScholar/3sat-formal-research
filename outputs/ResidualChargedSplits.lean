import ResidualBoundaryMemo

/-! Charge a split for its whole menu of distinct recursive children. -/
namespace CanonicalResidual.ChargedSplits

open scoped BigOperators
open BatchSeparators (candidates childMenu childPlans evaluatePlans)

def Affordable (weight price : Key → Nat) (f : Key) (boundary : Finset Nat) : Prop :=
  price f + (∑ g ∈ childMenu f boundary, weight g) ≤ weight f

instance (weight price : Key → Nat) (f : Key) (boundary : Finset Nat) :
    Decidable (Affordable weight price f boundary) := by
  unfold Affordable
  infer_instance

def choose (weight price : Key → Nat) (f : Key) (k : Nat) : Option (Finset Nat) :=
  (candidates f k).find? fun D => decide (Affordable weight price f D)

theorem choose_spec {weight price : Key → Nat} {f : Key} {k : Nat} {D : Finset Nat}
    (selected : choose weight price f k = some D) : Affordable weight price f D :=
  of_decide_eq_true (List.find?_some (p := fun D => decide (Affordable weight price f D)) selected)

theorem choose_exists {weight price : Key → Nat} {f : Key} {k : Nat} {D : Finset Nat}
    (candidate : D ∈ candidates f k) (affordable : Affordable weight price f D) :
    (choose weight price f k).isSome := by
  cases picked : choose weight price f k with
  | none =>
    have fail := (List.find?_eq_none.mp picked) D candidate
    simp [affordable] at fail
  | some => rfl

theorem child_weight_lt {weight price : Key → Nat} {f g : Key} {D : Finset Nat}
    (affordable : Affordable weight price f D) (positive : 0 < price f) (listed : g ∈ childMenu f D) :
    weight g < weight f := by
  have share : weight g ≤ ∑ h ∈ childMenu f D, weight h :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) listed
  unfold Affordable at affordable
  omega

def solvePiece (weight price : Key → Nat) (k cap : Nat) : Nat → Key → Bool
  | 0, f => BalancedComponents.solvePiece cap (vars f).card f
  | fuel+1, f =>
    match choose weight price f k with
    | none => BalancedComponents.solvePiece cap (vars f).card f
    | some D => evaluatePlans (childPlans f D) (solvePiece weight price k cap fuel)

theorem solvePiece_correct (weight price : Key → Nat) (k cap fuel : Nat) (f : Key) :
    solvePiece weight price k cap fuel f = true ↔ Sat f := by
  induction fuel generalizing f with
  | zero => exact BalancedComponents.solvePiece_correct cap _ f
  | succ fuel ih =>
    unfold solvePiece
    cases selected : choose weight price f k with
    | none => exact BalancedComponents.solvePiece_correct cap _ f
    | some D => rw [BatchSeparators.evaluatePlans_spec,BatchSeparators.sat_iff_childPlans f D]; simp only [ih]

def totalCharge (weight price : Key → Nat) (k : Nat) : Nat → Key → Nat
  | 0, f => price f
  | fuel+1, f =>
    match choose weight price f k with
    | none => price f
    | some D => price f + ∑ g ∈ childMenu f D, totalCharge weight price k fuel g

theorem totalCharge_le (weight price : Key → Nat) (k fuel : Nat) (f : Key)
    (leaf : ∀ g, price g ≤ weight g) : totalCharge weight price k fuel f ≤ weight f := by
  induction fuel generalizing f with
  | zero => exact leaf f
  | succ fuel ih =>
    unfold totalCharge
    cases selected : choose weight price f k with
    | none => exact leaf f
    | some D =>
      have sum := Finset.sum_le_sum (s := childMenu f D) (fun g _ => ih g)
      exact (Nat.add_le_add_left sum _).trans (choose_spec selected)

def powerWeight (degree : Nat) (f : Key) : Nat := max 1 ((vars f).card^degree)

theorem balanced_affordable {f : Key} {D : Finset Nat} {k : Nat}
    (candidate : D ∈ candidates f k) (balanced : BatchSeparators.Balanced f D) :
    Affordable (powerWeight (k+1)) (fun _ => 1) f D := by
  obtain ⟨active,pos,small⟩ := BatchSeparators.candidate_spec.mp candidate
  let n := (vars f).card
  have nPos : 0 < n := pos.trans_le (Finset.card_le_card active)
  have mass : (∑ g ∈ childMenu f D, powerWeight (k+1) g) ≤ n^k*(n-D.card) := by
    refine (BatchSeparators.childMenu_weight_le f D (powerWeight (k+1))).trans ?_
    have equals : ∀ bits ∈ D.powerset,
        (∑ S ∈ Components.blocks (BatchSeparators.residual f D bits),
          powerWeight (k+1) (Components.part (BatchSeparators.residual f D bits) S)) =
        ∑ S ∈ Components.blocks (BatchSeparators.residual f D bits), S.card^(k+1) := by
      intro bits _
      apply Finset.sum_congr rfl
      intro side listed
      unfold powerWeight
      rw [Components.vars_part listed]
      exact max_eq_right (Nat.succ_le_of_lt (Nat.pow_pos (Finset.card_pos.mpr (Components.block_nonempty listed))))
    rw [Finset.sum_congr rfl equals]
    exact BatchSeparators.batch_mass active small balanced
  have atLeast : 1 ≤ n^k := Nat.succ_le_of_lt (Nat.pow_pos nPos)
  unfold Affordable
  calc
    _ ≤ 1+n^k*(n-D.card) := Nat.add_le_add_left mass _
    _ ≤ n^k+n^k*(n-D.card) := Nat.add_le_add_right atLeast _
    _ = n^k*(n-D.card+1) := by rw [Nat.mul_succ,Nat.add_comm]
    _ ≤ n^(k+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := le_max_right ..

end CanonicalResidual.ChargedSplits

#print axioms CanonicalResidual.ChargedSplits.totalCharge_le
#print axioms CanonicalResidual.ChargedSplits.solvePiece_correct
#print axioms CanonicalResidual.ChargedSplits.balanced_affordable
