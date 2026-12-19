import ResidualMonotoneGuardRectangles

/-! A pair table can couple its two coordinates. Three accepted pairs still force
a bounded halfcube on each side. That local fact suffices for the four-bit obstruction. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.PairCapacity

open GuardTable

variable {aux : Finset Nat}

def side (i : Bool) (p : Nat × Nat) : Nat := if i then p.2 else p.1

def pool (T : Phase aux → Finset (Nat × Nat)) : Choices Bool aux :=
  fun i q => (T q).image (side i)

variable {T : Phase aux → Finset (Nat × Nat)} {B : Bool → Finset Nat}

structure Conditions (B : Bool → Finset Nat) (T : Phase aux → Finset (Nat × Nat)) : Prop where
  cover : ∀ v ∈ B false, ∀ w ∈ B true, ∃ q, (v, w) ∈ T q
  phaseCap : ∀ q, (T q).card ≤ 4
  threeForce : ∀ q, 3 ≤ (T q).card → ∀ i, ∃ x s, BoundedHalf (pool T) i x (q x) s

private theorem pool_has (i : Bool) {q : Phase aux} {p : Nat × Nat} (seen : p ∈ T q) :
    side i p ∈ pool T i q := Finset.mem_image_of_mem _ seen

private theorem one_covered (valid : Conditions B T) (sizes : ∀ i, 6 ≤ (B i).card)
    (i : Bool) {v : Nat} (inBlock : v ∈ B i) : ∃ q, v ∈ pool T i q := by
  obtain ⟨w, inOther⟩ := Finset.card_pos.mp (by have h := sizes (!i); omega : 0 < (B (!i)).card)
  cases i with
  | false =>
    obtain ⟨q, seen⟩ := valid.cover v inBlock w inOther
    exact ⟨q, pool_has false seen⟩
  | true =>
    obtain ⟨q, seen⟩ := valid.cover w inOther v inBlock
    exact ⟨q, pool_has true seen⟩

private theorem no_opposite (valid : Conditions B T) (sizes : ∀ i, 6 ≤ (B i).card)
    {i : Bool} {x : ↥aux} {a b : Bool} {s t : Finset Nat}
    (first : BoundedHalf (pool T) i x a s) (second : BoundedHalf (pool T) i x b t) : a = b := by
  by_contra different
  have included : B i ⊆ s ∪ t := by
    intro v hv
    obtain ⟨q, yes⟩ := one_covered valid sizes i hv
    by_cases atFirst : q x = a
    · exact Finset.mem_union_left _ (first.2 q atFirst yes)
    · have atSecond := (by decide : ∀ p a b : Bool, a ≠ b → p ≠ a → p = b) _ _ _ different atFirst
      exact Finset.mem_union_right _ (second.2 q atSecond yes)
  have bound := (Finset.card_le_card included).trans (Finset.card_union_le s t)
  have size := sizes i
  have capS := first.1
  have capT := second.1
  omega

private theorem avoid (valid : Conditions B T) (sizes : ∀ i, 6 ≤ (B i).card)
    {i : Bool} {x : ↥aux} {b : Bool} {s : Finset Nat}
    (bounded : BoundedHalf (pool T) i x b s) : avoidHalf (pool T) i x ≠ b := by
  classical
  by_cases yes : ∃ t, BoundedHalf (pool T) i x true t
  · obtain ⟨t, witness⟩ := yes
    have same := no_opposite valid sizes bounded witness
    simp [avoidHalf, same, show ∃ t, BoundedHalf (pool T) i x true t from ⟨t, witness⟩]
  · cases b
    · simp [avoidHalf, yes]
    · exact (yes ⟨s, bounded⟩).elim

private theorem complement_size {P s : Finset Nat} (large : 6 ≤ P.card) (small : s.card ≤ 2) :
    4 ≤ (P \ s).card := by
  have h := Finset.card_le_card_sdiff_add_card (s := P) (t := s)
  omega

private theorem complementary_pair (valid : Conditions B T)
    {x y : ↥aux} {a b : Bool} {s t : Finset Nat}
    (first : BoundedHalf (pool T) false x a s) (second : BoundedHalf (pool T) true y b t)
    {v w : Nat} (inLeft : v ∈ B false \ s) (inRight : w ∈ B true \ t) :
    ∃ q : Phase aux, q x = !a ∧ q y = !b ∧ (v, w) ∈ T q := by
  obtain ⟨vIn, vOut⟩ := Finset.mem_sdiff.mp inLeft
  obtain ⟨wIn, wOut⟩ := Finset.mem_sdiff.mp inRight
  obtain ⟨q, seen⟩ := valid.cover v vIn w wIn
  have flip : ∀ a b : Bool, a ≠ b → a = !b := by decide
  exact ⟨q, flip _ _ (fun same => vOut (first.2 q same (pool_has false seen))),
    flip _ _ (fun same => wOut (second.2 q same (pool_has true seen))), seen⟩

private theorem saturated (valid : Conditions B T) {L R : Finset Nat}
    {phases : Finset (Phase aux)} (few : phases.card ≤ 4) (enough : 16 ≤ L.card * R.card)
    (cover : L ×ˢ R ⊆ phases.biUnion T) {q : Phase aux} (inPhases : q ∈ phases) : 4 ≤ (T q).card := by
  classical
  by_contra short
  have upper := Finset.sum_lt_sum (f := fun p => (T p).card) (g := fun _ => 4)
    (fun p _ => valid.phaseCap p) ⟨q, inPhases, Nat.lt_of_not_ge short⟩
  simp only [Finset.sum_const, Nat.nsmul_eq_mul] at upper
  have lower := (Finset.card_le_card cover).trans Finset.card_biUnion_le
  rw [Finset.card_product] at lower
  omega

theorem align (valid : Conditions B T) (sizes : ∀ i, 6 ≤ (B i).card) (few : aux.card ≤ 4)
    {x y : ↥aux} {a b : Bool} {s t : Finset Nat}
    (first : BoundedHalf (pool T) false x a s) (second : BoundedHalf (pool T) true y b t) :
    x = y ∧ a = b := by
  classical
  let L := B false \ s
  let R := B true \ t
  have leftCount : 4 ≤ L.card := complement_size (sizes false) first.1
  have rightCount : 4 ≤ R.card := complement_size (sizes true) second.1
  obtain ⟨v, vIn⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
  obtain ⟨w, wIn⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  by_cases equal : x = y
  · subst y
    obtain ⟨p, px, py, _⟩ := complementary_pair valid first second vIn wIn
    have inv : ∀ a b : Bool, (!a) = (!b) → a = b := by decide
    exact ⟨rfl, inv _ _ (px.symm.trans py)⟩
  · let phases := Finset.univ.filter (fun p : Phase aux => p x = !a ∧ p y = !b)
    have cover : L ×ˢ R ⊆ phases.biUnion T := by
      rintro ⟨v, w⟩ member
      obtain ⟨hv, hw⟩ := Finset.mem_product.mp member
      obtain ⟨p, px, py, seen⟩ := complementary_pair valid first second hv hw
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, px, py⟩, seen⟩
    have count : phases.card ≤ 4 := by
      have bound := phase_bound_of_fixed phases {x, y} (by
        intro p hp r hr z hz
        obtain ⟨px, py⟩ := (Finset.mem_filter.mp hp).2
        obtain ⟨rx, ry⟩ := (Finset.mem_filter.mp hr).2
        rcases Finset.mem_insert.mp hz with rfl | atY
        · exact px.trans rx.symm
        · obtain rfl := Finset.mem_singleton.mp atY
          exact py.trans ry.symm)
      have two : ({x, y} : Finset ↥aux).card = 2 := by simp [equal]
      rw [two] at bound
      exact bound.trans (Nat.pow_le_pow_right (by decide) (by omega : aux.card - 2 ≤ 2))
    let q : Phase aux := fun z => if z = x then !a else if z = y then !b else avoidHalf (pool T) false z
    have qx : q x = !a := by simp [q]
    have reverse : y ≠ x := fun e => equal e.symm
    have qy : q y = !b := by simp [q, reverse]
    have member : q ∈ phases := Finset.mem_filter.mpr ⟨Finset.mem_univ _, qx, qy⟩
    have full := saturated valid count (Nat.mul_le_mul leftCount rightCount) cover member
    obtain ⟨z, u, bounded⟩ := valid.threeForce q (by omega) false
    have different : ∀ b : Bool, (!b) ≠ b := by decide
    by_cases zx : z = x
    · subst z
      exact (different a (qx.symm.trans (no_opposite valid sizes bounded first))).elim
    by_cases zy : z = y
    · subst z
      have allL : L ⊆ u := by
        intro v hv
        obtain ⟨p, _, py, seen⟩ := complementary_pair valid first second hv wIn
        exact bounded.2 p (py.trans qy.symm) (pool_has false seen)
      have bound := Finset.card_le_card allL
      have small := bounded.1
      omega
    have qz : q z = avoidHalf (pool T) false z := by simp [q, zx, zy]
    exact (avoid valid sizes bounded qz.symm).elim

theorem five_aux_of_coupled_table (valid : Conditions B T) (sizes : ∀ i, 6 ≤ (B i).card) :
    5 ≤ aux.card := by
  classical
  by_contra short
  have few : aux.card ≤ 4 := by omega
  let allPhases : Finset (Phase aux) := Finset.univ
  have coverage : B false ×ˢ B true ⊆ allPhases.biUnion T := by
    rintro ⟨v, w⟩ present
    obtain ⟨hv, hw⟩ := Finset.mem_product.mp present
    obtain ⟨q, yes⟩ := valid.cover v hv w hw
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, yes⟩
  have lower : 36 ≤ (allPhases.biUnion T).card :=
    (Nat.mul_le_mul (sizes false) (sizes true)).trans (by simpa using Finset.card_le_card coverage)
  have heavy : ∃ q, 3 ≤ (T q).card := by
    by_contra none
    push Not at none
    have phaseCount := phase_bound_of_fixed allPhases ∅ (by simp)
    simp only [Finset.card_empty, Nat.sub_zero] at phaseCount
    have count : allPhases.card ≤ 16 := phaseCount.trans (Nat.pow_le_pow_right (by decide) few)
    have upper := Finset.card_biUnion_le_card_mul allPhases T 2 (fun p _ => by have h := none p; omega)
    omega
  obtain ⟨q, three⟩ := heavy
  obtain ⟨x, s, first⟩ := valid.threeForce q three false
  obtain ⟨y, t, second⟩ := valid.threeForce q three true
  obtain ⟨equal, _⟩ := align valid sizes few first second
  subst y
  let rest := Finset.univ.filter (fun p : Phase aux => p x ≠ q x)
  have included : allPhases.biUnion T ⊆ (s ×ˢ t) ∪ rest.biUnion T := by
    intro p present
    obtain ⟨r, _, yes⟩ := Finset.mem_biUnion.mp present
    by_cases same : r x = q x
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨first.2 r same (pool_has false yes), second.2 r same (pool_has true yes)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, same⟩, yes⟩)
  have count : rest.card ≤ 8 := by
    have bound := phase_bound_of_fixed rest {x} (by
      intro p hp r hr z hz
      obtain rfl := Finset.mem_singleton.mp hz
      exact (by decide : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b) _ _ _
        (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2)
    simp only [Finset.card_singleton] at bound
    exact bound.trans (Nat.pow_le_pow_right (by decide) (by omega : aux.card - 1 ≤ 3))
  have restCap := Finset.card_biUnion_le_card_mul rest T 2 (by
    intro p member
    by_contra large
    obtain ⟨z, u, other⟩ := valid.threeForce p (by omega) false
    obtain ⟨equal, value⟩ := align valid sizes few other second
    subst z
    exact (Finset.mem_filter.mp member).2 value)
  have activeCap : (s ×ˢ t).card ≤ 4 := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul first.1 second.1
  have upper := (Finset.card_le_card included).trans (Finset.card_union_le _ _)
  omega

end CanonicalResidual.WideAuxiliary.JointBoundary.PairCapacity
