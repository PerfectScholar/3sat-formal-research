import ModThreePairMasksPrimeHorn

/-! The signed Horn test for affine masks can be read from the active
coefficients, before emitting truth-table clauses. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.Prime.Threshold

open CoordinateMasks (active)
open Peel (patch)
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Horn (signedMeet)

set_option maxHeartbeats 1900000
set_option maxRecDepth 16000

def flipAt (a : Nat → Bool) (i : Nat) : Nat → Bool := patch a i (!a i)

def increment (r : Row) (m : Nat → Bool) (i : Nat) : F :=
  if m i then -(r.coeffs.getD i 0) else r.coeffs.getD i 0

def NearTop (n : Nat) (r : Row) (mask : Nat → Bool) : Prop :=
  ∀ a,value r (seed n a) = 2 → ∀ i ∈ support r,∀ j ∈ support r,
    a i = mask i → a j = mask j → i = j

private theorem patch_same (a : Nat → Bool) (i : Nat) : patch a i (a i) = a := by
  funext j
  by_cases h : j = i <;> simp [patch,h]

theorem flip_value {n : Nat} {r : Row} (size : r.coeffs.length = n) (a : Nat → Bool) (i : Nat) :
    value r (seed n (flipAt a i)) = value r (seed n a) + increment r a i := by
  have same := congrArg (fun x => value r (seed n x)) (patch_same a i)
  have delta := Peel.value_delta size a i
  cases h : a i <;> simp only [h] at same
  · rw [same,sub_eq_iff_eq_add] at delta
    simpa only [flipAt,increment,h,Bool.not_false,Bool.false_eq_true,ite_false,add_comm] using delta
  · simp only [flipAt,increment,h,Bool.not_true,ite_true,same] at delta ⊢
    linear_combination -delta

theorem increment_nonzero (r : Row) (m : Nat → Bool) {i : Nat} (hi : i ∈ support r) :
    increment r m i ≠ 0 := by
  have nonzero : r.coeffs.getD i 0 ≠ 0 := by simpa [Peel.reads] using reads_support r hi
  cases h : m i <;> simp only [increment,h,Bool.false_eq_true,ite_false,ite_true,neg_ne_zero] <;> exact nonzero

theorem value_congr {n : Nat} {r : Row} (size : r.coeffs.length = n) {a b : Nat → Bool}
    (agree : ∀ i ∈ support r,a i = b i) : value r (seed n a) = value r (seed n b) := by
  rw [CoordinateMasks.value_active,CoordinateMasks.value_active]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [bit_at _ (active_lt size hp),bit_at _ (active_lt size hp),
    agree p.2 (List.mem_map_of_mem hp)]

private theorem meet_apply (m a b : Nat → Bool) (i : Nat) :
    signedMeet m a b i = if m i then a i || b i else a i && b i := by
  cases hm : m i <;> cases ha : a i <;> cases hb : b i <;> simp
    [signedMeet,PolarityChange.assignment,SignedPropagationSubstitution.signedValue,hm,ha,hb]

private theorem meet_returns (m a : Nat → Bool) {i j : Nat}
    (different : i ≠ j) (hi : a i = m i) (hj : a j = m j) :
    signedMeet m (flipAt a i) (flipAt a j) = a := by
  funext k
  rw [meet_apply]
  by_cases first : k = i
  · subst k
    cases h : m i <;> simp [flipAt,patch,different,hi,h]
  by_cases second : k = j
  · subst k
    cases h : m j <;> simp [flipAt,patch,first,hj,h]
  · cases h : m k <;> simp [flipAt,patch,first,second]

private theorem meet_diff_left : ∀ m a b : Bool,
    (if m then a || b else a && b) ≠ a →
      (if m then a || b else a && b) = m ∧ (if m then a || b else a && b) = b := by
  decide +kernel

private theorem meet_diff_right : ∀ m a b : Bool,
    (if m then a || b else a && b) ≠ b → (if m then a || b else a && b) = m := by
  decide +kernel

theorem meet_iff_nearTop {n : Nat} {r : Row} (size : r.coeffs.length = n) (m : Nat → Bool) :
    MeetClosed n r m ↔ NearTop n r m := by
  constructor
  · intro closed a bad i hi j hj sameI sameJ
    by_contra different
    have good (k : Nat) (hk : k ∈ support r) : value r (seed n (flipAt a k)) ≠ 2 := by
      rw [flip_value size,bad]
      simpa using increment_nonzero r a hk
    exact closed _ _ (good i hi) (good j hj) (by rwa [meet_returns m a different sameI sameJ])
  · intro near a b goodA goodB bad
    let z := signedMeet m a b
    have differs (s : Nat → Bool) (good : value r (seed n s) ≠ 2) :
        ∃ i ∈ support r,z i ≠ s i := by
      by_contra none
      have agree (i : Nat) (hi : i ∈ support r) : z i = s i := by
        by_contra no
        exact none ⟨i,hi,no⟩
      exact good ((value_congr size agree).symm.trans bad)
    obtain ⟨i,hi,di⟩ := differs a goodA
    obtain ⟨j,hj,dj⟩ := differs b goodB
    have left : z i = m i ∧ z i = b i := by
      simp only [z,meet_apply] at di ⊢
      exact meet_diff_left _ _ _ di
    have right : z j = m j := by
      simp only [z,meet_apply] at dj ⊢
      exact meet_diff_right _ _ _ dj
    have same := near z bad i hi j hj left.1 right
    exact dj (same ▸ left.2)

private theorem two_bits_hit : ∀ (v d e : F),d ≠ 0 → e ≠ 0 →
    ∃ a b : Bool,v + bit a * d + bit b * e = 2 := by decide +kernel

private def flipIf (a : Nat → Bool) (i : Nat) (b : Bool) : Nat → Bool :=
  if b then flipAt a i else a

private theorem flipIf_other (a : Nat → Bool) {i j : Nat} (h : j ≠ i) (b : Bool) :
    flipIf a i b j = a j := by
  cases b <;> simp [flipIf,flipAt,patch,h]

private theorem flipIf_value {n : Nat} {r : Row} (size : r.coeffs.length = n)
    (a : Nat → Bool) (i : Nat) (b : Bool) :
    value r (seed n (flipIf a i b)) = value r (seed n a) + bit b * increment r a i := by
  cases b
  · change value r (seed n a) = value r (seed n a) + 0 * increment r a i
    ring
  · simpa [flipIf,bit] using flip_value size a i

theorem wide_not_meet {n : Nat} {r : Row} (size : r.coeffs.length = n)
    (wide : 4 ≤ (support r).length) (m : Nat → Bool) : ¬ MeetClosed n r m := by
  intro closed
  let p (i : Fin 4) := (support r)[i.val]'(i.isLt.trans_le wide)
  have used (i : Fin 4) : p i ∈ support r := List.getElem_mem _
  have distinct : Function.Injective p := fun i j h =>
    Fin.ext ((support_nodup r).getElem_inj_iff.mp h)
  have apart (i j : Fin 4) (h : i ≠ j) : p i ≠ p j := fun e => h (distinct e)
  obtain ⟨s,t,bad⟩ := two_bits_hit (value r (seed n m)) (increment r m (p 0)) (increment r m (p 1))
    (increment_nonzero r m (used 0)) (increment_nonzero r m (used 1))
  let a := flipIf m (p 0) s
  let w := flipIf a (p 1) t
  have atOne : a (p 1) = m (p 1) := flipIf_other m (apart 1 0 (by decide)) s
  have sum : value r (seed n w) = 2 := by
    change value r (seed n (flipIf a (p 1) t)) = 2
    rw [flipIf_value size,show value r (seed n a) =
      value r (seed n m) + bit s * increment r m (p 0) from flipIf_value size _ _ _]
    simpa [increment,atOne] using bad
  have stays (i : Fin 4) (h0 : i ≠ 0) (h1 : i ≠ 1) : w (p i) = m (p i) :=
    (flipIf_other a (apart i 1 h1) t).trans (flipIf_other m (apart i 0 h0) s)
  have forced := (meet_iff_nearTop size m).mp closed w sum (p 2) (used 2) (p 3) (used 3)
    (stays 2 (by decide) (by decide)) (stays 3 (by decide) (by decide))
  exact apart 2 3 (by decide) forced

theorem four_mask_never_horn {n : Nat} {r : Row} (size : r.coeffs.length = n)
    (wide : (support r).length = 4) (m : Nat → Bool) :
    ¬ (PolarityChange.formula m (localCNF r)).IsHorn :=
  fun horn => wide_not_meet size (by omega) m ((local_horn_iff size (by omega) m).mp horn)

theorem solveRows_needs_three {n : Nat} {rows : System} (size : Width n rows)
    {b : Bool} (hit : solveRows rows = some b) : ∀ r ∈ rows,(support r).length ≤ 3 := by
  obtain ⟨f,compiled,_⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨m,common⟩ := (solveRows_available size compiled).mp (by simp [hit])
  intro r hr
  by_contra! more
  exact wide_not_meet (size r hr) (by omega) m (common r hr)

end CanonicalResidual.ModThreeDense.PairMasks.Prime.Threshold
