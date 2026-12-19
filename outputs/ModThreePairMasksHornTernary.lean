import ModThreePairMasksHornThreshold

namespace CanonicalResidual.ModThreeDense.PairMasks.Prime.Threshold

open CoordinateMasks (active)

set_option maxHeartbeats 2150000
set_option maxRecDepth 16500

theorem three_tests {n : Nat} {r : Row} (size : r.coeffs.length = n)
    {i j k : Nat} (shape : support r = [i,j,k]) (m : Nat → Bool) :
    MeetClosed n r m ↔
      value r (seed n m) ≠ 2 ∧ value r (seed n (flipAt m i)) ≠ 2 ∧
        value r (seed n (flipAt m j)) ≠ 2 ∧ value r (seed n (flipAt m k)) ≠ 2 := by
  have nd : [i,j,k].Nodup := shape ▸ support_nodup r
  have diff : i ≠ j ∧ i ≠ k ∧ j ≠ k := by simpa [and_assoc] using nd
  have hi : i ∈ support r := by simp [shape]
  have hj : j ∈ support r := by simp [shape]
  have hk : k ∈ support r := by simp [shape]
  rw [meet_iff_nearTop size]
  constructor
  · intro near
    refine ⟨fun bad => diff.1 (near m bad i hi j hj rfl rfl),?_⟩
    refine ⟨fun bad => diff.2.2 (near _ bad j hj k hk ?_ ?_),?_⟩
    · simp [flipAt,Peel.patch,diff.1.symm]
    · simp [flipAt,Peel.patch,diff.2.1.symm]
    refine ⟨fun bad => diff.2.1 (near _ bad i hi k hk ?_ ?_),
      fun bad => diff.1 (near _ bad i hi j hj ?_ ?_)⟩
    · simp [flipAt,Peel.patch,diff.1]
    · simp [flipAt,Peel.patch,diff.2.2.symm]
    · simp [flipAt,Peel.patch,diff.2.1]
    · simp [flipAt,Peel.patch,diff.2.2]
  · rintro ⟨base,gi,gj,gk⟩ a denied x hx y hy ax ay
    by_contra opposite
    have prevent (t : Nat) (pull : ∀ s ∈ support r,s = x ∨ s = y ∨ s = t)
        (okay : value r (seed n (flipAt m t)) ≠ 2) : False := by
      by_cases same : a t = m t
      · have agree (s : Nat) (hs : s ∈ support r) : a s = m s := by
          rcases pull s hs with rfl | rfl | rfl
          · exact ax
          · exact ay
          · exact same
        exact base ((value_congr size agree).symm.trans denied)
      · have flip : a t = !m t := by cases h : m t <;> cases v : a t <;> simp_all
        have agree (s : Nat) (hs : s ∈ support r) : a s = flipAt m t s := by
          by_cases key : s = t
          · subst s
            simpa [flipAt,Peel.patch] using flip
          · rcases pull s hs with rfl | rfl | eq
            · simpa [flipAt,Peel.patch,key] using ax
            · simpa [flipAt,Peel.patch,key] using ay
            · contradiction
        exact okay ((value_congr size agree).symm.trans denied)
    simp only [shape,List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact opposite rfl
    · exact prevent k (by intro s hs; simpa [shape] using hs) gk
    · exact prevent j (by intro s hs; simpa [shape,or_comm,or_left_comm,or_assoc] using hs) gj
    · exact prevent k (by intro s hs; simpa [shape,or_comm,or_left_comm,or_assoc] using hs) gk
    · exact opposite rfl
    · exact prevent i (by intro s hs; simpa [shape,or_comm,or_left_comm,or_assoc] using hs) gi
    · exact prevent j (by intro s hs; simpa [shape,or_comm,or_left_comm,or_assoc] using hs) gj
    · exact prevent i (by intro s hs; simpa [shape,or_comm,or_left_comm,or_assoc] using hs) gi
    · exact opposite rfl

def plusMask (r : Row) (i : Nat) : Bool := r.coeffs.getD i 0 == 2

def basePlus (r : Row) : F :=
  ((active r.coeffs 0).map fun p => p.1 * bit (p.1 == 2)).sum - r.rhs

private theorem delta_phases : ∀ (v : F) (m : Bool),v ≠ 0 →
    ((if m then -v else v) = 1 ↔ m = (v == 2)) ∧
      ((if m then -v else v) = 2 ↔ m = !(v == 2)) := by decide +kernel

private theorem increments (r : Row) (m : Nat → Bool) {i : Nat} (hi : i ∈ support r) :
    (increment r m i = 1 ↔ m i = plusMask r i) ∧
      (increment r m i = 2 ↔ m i = !plusMask r i) := by
  have nonzero : r.coeffs.getD i 0 ≠ 0 := by simpa [Peel.reads] using reads_support r hi
  exact delta_phases _ _ nonzero

private theorem one_increment : ∀ v d : F,v ≠ 2 → d ≠ 0 → v+d ≠ 2 →
    (v = 0 ∧ d = 1) ∨ (v = 1 ∧ d = 2) := by
  intro v d base nonzero next
  fin_cases v <;> fin_cases d <;>
    first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩ |
      exact (base rfl).elim | exact (nonzero rfl).elim | exact (next rfl).elim

private theorem ternary_arithmetic : ∀ v a b c : F,a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ((v ≠ 2 ∧ v+a ≠ 2 ∧ v+b ≠ 2 ∧ v+c ≠ 2) ↔
      ((v = 0 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨ (v = 1 ∧ a = 2 ∧ b = 2 ∧ c = 2))) := by
  intro v a b c ha hb hc
  constructor
  · rintro ⟨base,nextA,nextB,nextC⟩
    have A := one_increment v a base ha nextA
    have B := one_increment v b base hb nextB
    have C := one_increment v c base hc nextC
    rcases A with ⟨h,rfl⟩ | ⟨h,rfl⟩ <;> subst v
    · refine Or.inl ⟨rfl,rfl,?_⟩
      exact ⟨(B.resolve_right (fun no => zero_ne_one no.1)).2,
        (C.resolve_right (fun no => zero_ne_one no.1)).2⟩
    · refine Or.inr ⟨rfl,rfl,?_⟩
      exact ⟨(B.resolve_left (fun no => one_ne_zero no.1)).2,
        (C.resolve_left (fun no => one_ne_zero no.1)).2⟩
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩)
    all_goals exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem entry_coeff {r : Row} {p : F × Nat} (hp : p ∈ active r.coeffs 0) :
    r.coeffs.getD p.2 0 = p.1 := by
  have located := List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hp).1
  simp [List.getD_eq_getElem?_getD,located]

theorem base_plus_exact {n : Nat} {r : Row} (size : r.coeffs.length = n) :
    value r (seed n (plusMask r)) = basePlus r := by
  rw [CoordinateMasks.value_active]
  unfold basePlus
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [bit_at _ (active_lt size hp)]
  simp only [plusMask,entry_coeff hp]

private theorem coefficient_complement : ∀ a : F,a ≠ 0 →
    a * bit (!(a == 2)) = a * bit (a == 2) + 1 := by decide +kernel

theorem base_minus_exact {n : Nat} {r : Row} (size : r.coeffs.length = n)
    (arity : (support r).length = 3) : value r (seed n (fun i => !plusMask r i)) = basePlus r := by
  rw [CoordinateMasks.value_active]
  unfold basePlus
  have counted : (active r.coeffs 0).length = 3 := by simpa [support] using arity
  have per :
      ((active r.coeffs 0).map (fun p => p.1 * (seed n (fun i => !plusMask r i)).getD p.2 0)).sum =
        ((active r.coeffs 0).map (fun p => p.1 * bit (p.1 == 2) + 1)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    rw [bit_at _ (active_lt size hp)]
    have c : p.1 ≠ 0 := bne_iff_ne.mp (List.mem_filter.mp hp).2
    exact (by simpa only [plusMask,entry_coeff hp] using coefficient_complement p.1 c)
  rw [per,List.sum_map_add]
  have three : ((active r.coeffs 0).map (fun _ => (1 : F))).sum = 0 := by
    change ((active r.coeffs 0).map (Function.const _ (1 : F))).sum = 0
    rw [List.map_const,List.sum_replicate,counted]
    decide +kernel
  rw [three,add_zero]

theorem ternary_orientation_iff {n : Nat} {r : Row} (size : r.coeffs.length = n)
    {i j k : Nat} (shape : support r = [i,j,k]) (m : Nat → Bool) :
    MeetClosed n r m ↔
      (basePlus r = 0 ∧ ∀ x ∈ support r,m x = plusMask r x) ∨
      (basePlus r = 1 ∧ ∀ x ∈ support r,m x = !plusMask r x) := by
  have hi : i ∈ support r := by simp [shape]
  have hj : j ∈ support r := by simp [shape]
  have hk : k ∈ support r := by simp [shape]
  have arity : (support r).length = 3 := by simp [shape]
  rw [three_tests size shape,flip_value size,flip_value size,flip_value size]
  rw [ternary_arithmetic _ _ _ _ (increment_nonzero r m hi) (increment_nonzero r m hj)
    (increment_nonzero r m hk),(increments r m hi).1,(increments r m hj).1,(increments r m hk).1,
    (increments r m hi).2,(increments r m hj).2,(increments r m hk).2]
  have high : (∀ x ∈ support r,m x = plusMask r x) →
      value r (seed n m) = basePlus r := fun h => (value_congr size h).trans (base_plus_exact size)
  have low : (∀ x ∈ support r,m x = !plusMask r x) →
      value r (seed n m) = basePlus r := fun h => (value_congr size h).trans (base_minus_exact size arity)
  have all (f : Nat → Bool) : (∀ x ∈ support r,m x = f x) ↔
      m i = f i ∧ m j = f j ∧ m k = f k := by simp [shape]
  constructor
  · rintro (⟨root,pins⟩ | ⟨root,pins⟩)
    · have agree := (all (plusMask r)).mpr pins
      exact Or.inl ⟨(high agree).symm.trans root,agree⟩
    · have agree := (all (fun x => !plusMask r x)).mpr pins
      exact Or.inr ⟨(low agree).symm.trans root,agree⟩
  · rintro (⟨root,pins⟩ | ⟨root,pins⟩)
    · exact Or.inl ⟨(high pins).trans root,(all (plusMask r)).mp pins⟩
    · exact Or.inr ⟨(low pins).trans root,(all (fun x => !plusMask r x)).mp pins⟩

theorem ternary_unique {n : Nat} {r : Row} (size : r.coeffs.length = n)
    {i j k : Nat} (shape : support r = [i,j,k]) {a b : Nat → Bool}
    (left : MeetClosed n r a) (right : MeetClosed n r b) :
    ∀ x ∈ support r,a x = b x := by
  rcases (ternary_orientation_iff size shape a).mp left with ⟨zero,pins⟩ | ⟨one,pins⟩ <;>
    rcases (ternary_orientation_iff size shape b).mp right with ⟨root,fixed⟩ | ⟨root,fixed⟩
  · exact fun i hi => (pins i hi).trans (fixed i hi).symm
  · rw [zero] at root
    exact (zero_ne_one root).elim
  · rw [one] at root
    exact (one_ne_zero root).elim
  · exact fun i hi => (pins i hi).trans (fixed i hi).symm

end CanonicalResidual.ModThreeDense.PairMasks.Prime.Threshold
