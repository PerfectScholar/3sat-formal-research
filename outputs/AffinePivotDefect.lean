import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

/-! A quantitative pivot rule for affine-literal CNF. Rows are written in
    coordinates in which the pivot is (1,0). The two rows (0,v) and (1,v)
    have the same surviving direction after the pivot is fixed. -/

namespace AffinePivotDefect

open Module

abbrev F₂ := ZMod 2

theorem bit_cases (a : F₂) : a = 0 ∨ a = 1 := by
  have lt := ZMod.val_lt a
  have h : a.val = 0 ∨ a.val = 1 := by omega
  rcases h with zero | one
  · exact Or.inl ((ZMod.val_injective 2) (by simpa using zero))
  · exact Or.inr ((ZMod.val_injective 2) (one.trans (show (1 : Nat) = (1 : F₂).val from rfl)))

variable {V : Type} [AddCommGroup V] [Module F₂ V]

abbrev Rows (V : Type) := Finset (F₂ × V)

def pivot : F₂ × V := (1, 0)

section Count

variable [DecidableEq V]

def layer (s : Rows V) (b : F₂) : Finset V :=
  (s.filter fun r => r.1 = b).image Prod.snd

omit [AddCommGroup V] [Module F₂ V] in
theorem mem_layer (s : Rows V) (b : F₂) (v : V) :
    v ∈ layer s b ↔ (b, v) ∈ s := by
  constructor
  · intro h
    obtain ⟨row, hrow, tail⟩ := Finset.mem_image.mp h
    obtain ⟨inside, head⟩ := Finset.mem_filter.mp hrow
    have equal : row = (b, v) := Prod.ext head tail
    simpa only [equal] using inside
  · intro h
    exact Finset.mem_image.mpr ⟨(b, v), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

def project (s : Rows V) : Finset V := (s.image Prod.snd).erase 0

def collisions (s : Rows V) : Finset V := layer s 0 ∩ layer s 1

omit [AddCommGroup V] [Module F₂ V] in
theorem mem_collisions (s : Rows V) (v : V) :
    v ∈ collisions s ↔ (0, v) ∈ s ∧ (1, v) ∈ s := by
  simp [collisions, mem_layer]

omit [AddCommGroup V] [Module F₂ V] in
private theorem layer_card (s : Rows V) (b : F₂) :
    (layer s b).card = (s.filter fun r => r.1 = b).card := by
  apply Finset.card_image_of_injOn
  intro u hu v hv tail
  have headu := (Finset.mem_filter.mp hu).2
  have headv := (Finset.mem_filter.mp hv).2
  exact Prod.ext (headu.trans headv.symm) tail

omit [AddCommGroup V] [Module F₂ V] in
private theorem layer_sum (s : Rows V) : (layer s 0).card + (layer s 1).card = s.card := by
  rw [layer_card, layer_card]
  have neg : (s.filter fun r => r.1 ≠ 0) = s.filter fun r => r.1 = 1 := by
    ext r
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    rcases bit_cases r.1 with h | h <;> simp [h]
  rw [← neg]
  exact Finset.card_filter_add_card_filter_not (s := s) _

omit [AddCommGroup V] [Module F₂ V] in
private theorem layer_union (s : Rows V) : layer s 0 ∪ layer s 1 = s.image Prod.snd := by
  ext v
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_image.mpr ⟨(0, v), (mem_layer s 0 v).mp h, rfl⟩
    · exact Finset.mem_image.mpr ⟨(1, v), (mem_layer s 1 v).mp h, rfl⟩
  · intro h
    obtain ⟨r, h, hv⟩ := Finset.mem_image.mp h
    rcases bit_cases r.1 with bit | bit
    · have eq : r = (0, v) := Prod.ext bit hv
      exact Finset.mem_union.mpr (Or.inl ((mem_layer s 0 v).mpr (eq ▸ h)))
    · have eq : r = (1, v) := Prod.ext bit hv
      exact Finset.mem_union.mpr (Or.inr ((mem_layer s 1 v).mpr (eq ▸ h)))

omit [Module F₂ V] in
theorem project_card (s : Rows V) (noZero : (0 : F₂ × V) ∉ s) :
    (project s).card + (collisions s).card + (if pivot ∈ s then 1 else 0) = s.card := by
  have un := Finset.card_union_add_card_inter (layer s 0) (layer s 1)
  rw [layer_union, layer_sum] at un
  have zeroIn : (0 : V) ∈ s.image Prod.snd ↔ pivot ∈ s := by
    rw [← layer_union, Finset.mem_union, mem_layer, mem_layer]
    exact or_iff_right noZero
  by_cases member : pivot ∈ s
  · have drops := Finset.card_erase_add_one (zeroIn.mpr member)
    simp only [project, collisions, ite_eq_left member]
    change _ + (layer s 0 ∩ layer s 1).card + 1 = _
    omega
  · have same := Finset.erase_eq_of_notMem (mt zeroIn.mp member)
    simp only [project, same, collisions, ite_eq_right member, Nat.add_zero]
    exact un

noncomputable def defect (s : Finset V) : Nat :=
  s.card - finrank F₂ (Submodule.span F₂ (s : Set V))

private theorem mapSpan (s : Rows V) :
    (Submodule.span F₂ (s : Set (F₂ × V))).map (LinearMap.snd F₂ F₂ V) =
      Submodule.span F₂ (project s : Set V) := by
  rw [← Submodule.span_image]
  have eq : (LinearMap.snd F₂ F₂ V) '' (s : Set (F₂ × V)) = (s.image Prod.snd : Set V) := by
    simp [Finset.coe_image]
  rw [eq]
  simp [project, Finset.coe_erase]

private theorem splitSpan (s : Rows V) (hp : pivot ∈ Submodule.span F₂ (s : Set (F₂ × V))) :
    Submodule.span F₂ (s : Set (F₂ × V)) =
      (⊤ : Submodule F₂ F₂).prod (Submodule.span F₂ (project s : Set V)) := by
  let W := Submodule.span F₂ (s : Set (F₂ × V))
  have vertical (a : F₂) : (a, (0 : V)) ∈ W := by
    simpa [pivot, W] using W.smul_mem a hp
  apply le_antisymm
  · refine Submodule.span_le.mpr (fun r hr => ?_)
    refine ⟨Submodule.mem_top, ?_⟩
    rw [← mapSpan s]
    exact Submodule.mem_map.mpr ⟨r, Submodule.subset_span hr, rfl⟩
  · intro row full
    have tail : row.2 ∈ Submodule.span F₂ (project s : Set V) := full.2
    rw [← mapSpan s] at tail
    obtain ⟨u, hu, eq⟩ := Submodule.mem_map.mp tail
    have zero : (0, row.2) ∈ W := by
      have reduced := W.sub_mem hu (vertical u.1)
      change u.2 = row.2 at eq
      have reduceEq : u - (u.1, (0 : V)) = ((0 : F₂), row.2) := by
        apply Prod.ext
        · change u.1 - u.1 = 0
          simp
        · change u.2 - 0 = row.2
          simpa using eq
      exact reduceEq ▸ reduced
    have packed := W.add_mem (vertical row.1) zero
    simpa [Prod.mk_add_mk] using packed

noncomputable def rankDrop (s : Rows V) : Nat := by
  classical
  exact if pivot ∈ Submodule.span F₂ (s : Set (F₂ × V)) then 1 else 0

theorem rank_projection (s : Rows V) :
    finrank F₂ (Submodule.span F₂ (project s : Set V)) +
      rankDrop s =
      finrank F₂ (Submodule.span F₂ (s : Set (F₂ × V))) := by
  classical
  by_cases hp : pivot ∈ Submodule.span F₂ (s : Set (F₂ × V))
  · rw [rankDrop, ite_eq_left hp]
    have split := (Submodule.prodEquiv (⊤ : Submodule F₂ F₂)
      (Submodule.span F₂ (project s : Set V))).finrank_eq
    rw [Module.finrank_prod, finrank_top, CommSemiring.finrank_self] at split
    rw [splitSpan s hp]
    omega
  · rw [rankDrop, ite_eq_right hp, Nat.add_zero]
    let W := Submodule.span F₂ (s : Set (F₂ × V))
    let f := (LinearMap.snd F₂ F₂ V).comp W.subtype
    have rangeEq : LinearMap.range f = W.map (LinearMap.snd F₂ F₂ V) := by
      ext v
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨u.val, u.property, hu⟩
      · rintro ⟨u, hu, hv⟩
        exact ⟨⟨u, hu⟩, hv⟩
    have trivialKer : LinearMap.ker f = ⊥ := by
      apply eq_bot_iff.mpr
      intro u belongs
      have last : u.val.2 = 0 := LinearMap.mem_ker.mp belongs
      rcases bit_cases u.val.1 with zero | one
      · rw [Submodule.mem_bot]
        exact Subtype.ext (Prod.ext zero last)
      · exact False.elim (hp ((Prod.ext one last : u.val = pivot) ▸ u.property))
    have count := f.finrank_range_add_finrank_ker
    rw [rangeEq, show W.map (LinearMap.snd F₂ F₂ V) = _ from mapSpan s, trivialKer,
      finrank_bot, Nat.add_zero] at count
    exact count

/-- Exact change in the number of independent linear dependencies. A pivot
    already present among the rows deletes one row and one rank dimension.
    Every additional collision therefore removes one dependency. -/
theorem defect_projection (s : Rows V) (noZero : (0 : F₂ × V) ∉ s) :
    defect (project s) + (collisions s).card + (if pivot ∈ s then 1 else 0) =
      defect s + rankDrop s := by
  classical
  have count := project_card s noZero
  have rank := rank_projection s
  have oldBound := finrank_span_finset_le_card (R := F₂) s
  have newBound := finrank_span_finset_le_card (R := F₂) (project s)
  change finrank F₂ (Submodule.span F₂ (s : Set (F₂ × V))) ≤ s.card at oldBound
  change finrank F₂ (Submodule.span F₂ (project s : Set V)) ≤ (project s).card at newBound
  unfold defect
  omega

theorem defect_projection_of_member (s : Rows V) (noZero : (0 : F₂ × V) ∉ s) (hp : pivot ∈ s) :
    defect (project s) + (collisions s).card = defect s := by
  have eq := defect_projection s noZero
  have spanMem : pivot ∈ Submodule.span F₂ (s : Set (F₂ × V)) := Submodule.subset_span hp
  simpa [hp, rankDrop, spanMem] using eq

theorem member_pivot_drops_iff_collision (s : Rows V)
    (noZero : (0 : F₂ × V) ∉ s) (hp : pivot ∈ s) :
    defect (project s) < defect s ↔ (collisions s).Nonempty := by
  have balance := defect_projection_of_member s noZero hp
  rw [← Finset.card_pos]
  omega

theorem defect_nonincreasing_under_erase (s : Finset V) (v : V) :
    defect (s.erase v) ≤ defect s := by
  by_cases h : v ∈ s
  · let U := Submodule.span F₂ (↑(s.erase v) : Set V)
    have restore : insert v (s.erase v) = s := Finset.insert_erase h
    have spanRestore : Submodule.span F₂ (s : Set V) = (F₂ ∙ v) ⊔ U := by
      rw [← restore, Finset.coe_insert, Submodule.span_insert]
    have line : finrank F₂ (F₂ ∙ v) ≤ 1 := by
      by_cases zero : v = 0
      · rw [zero, Submodule.span_zero_singleton, finrank_bot]
        decide
      · rw [finrank_span_singleton zero]
    have upper : finrank F₂ (Submodule.span F₂ (s : Set V)) ≤ finrank F₂ U + 1 := by
      rw [spanRestore]
      have add := Submodule.finrank_sup_add_finrank_inf_eq (F₂ ∙ v) U
      omega
    have count := Finset.card_erase_add_one h
    unfold defect
    change (s.erase v).card - finrank F₂ U ≤ s.card - finrank F₂ (Submodule.span F₂ (s : Set V))
    omega
  · simp [Finset.erase_eq_of_notMem h]

end Count

/-- Subtract the tail of an arbitrary pivot whose first component is one.
    Reordering coordinates makes this available for any nonzero row. -/
def rectify (tail : V) : (F₂ × V) ≃ₗ[F₂] (F₂ × V) where
  toFun row := (row.1, row.2 - row.1 • tail)
  invFun row := (row.1, row.2 + row.1 • tail)
  left_inv row := by
    apply Prod.ext
    · rfl
    · simp
  right_inv row := by
    apply Prod.ext
    · rfl
    · simp
  map_add' r s := by
    apply Prod.ext
    · rfl
    · change r.2 + s.2 - (r.1 + s.1) • tail = (r.2 - r.1 • tail) + (s.2 - s.1 • tail)
      rw [add_smul]
      abel
  map_smul' b r := by
    apply Prod.ext
    · rfl
    · change b • r.2 - (b * r.1) • tail = b • (r.2 - r.1 • tail)
      rw [smul_sub, mul_smul]

@[simp] theorem rectify_pivot (tail : V) : rectify tail (1, tail) = pivot := by
  change ((1 : F₂), tail - (1 : F₂) • tail) = ((1 : F₂), (0 : V))
  simp

abbrev Clause (V : Type) := List (V × F₂)
abbrev ClauseSet (V : Type) := List (Clause V)

def Satisfied (f : ClauseSet V) (x : V →ₗ[F₂] F₂) : Prop :=
  ∀ c ∈ f, ∃ lit ∈ c, x lit.1 = lit.2

def substitute (b : F₂) (f : ClauseSet (F₂ × V)) : ClauseSet V :=
  f.map (fun c => c.map (fun l => (l.1.2, l.2 - l.1.1 * b)))

def lift (b : F₂) (x : V →ₗ[F₂] F₂) : (F₂ × V) →ₗ[F₂] F₂ :=
  (b • (LinearMap.id : F₂ →ₗ[F₂] F₂)).coprod x

private theorem lift_formula (b : F₂) (x : V →ₗ[F₂] F₂) (r : F₂ × V) :
    lift b x r = r.1 * b + x r.2 := by
  simp [lift, LinearMap.coprod_apply, mul_comm]

theorem project_preserves_exactly (b : F₂) (f : ClauseSet (F₂ × V)) (x : V →ₗ[F₂] F₂) :
    Satisfied (substitute b f) x ↔ Satisfied f (lift b x) := by
  unfold Satisfied substitute
  simp only [List.forall_mem_map, lift_formula]
  refine forall_congr' fun c => ?_
  refine imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨row, mem, value⟩
    obtain ⟨lit, before, rfl⟩ := List.mem_map.mp mem
    refine ⟨lit, before, ?_⟩
    change x lit.1.2 = lit.2 - lit.1.1 * b at value
    rw [value]
    abel
  · rintro ⟨lit, mem, value⟩
    refine ⟨(lit.1.2, lit.2 - lit.1.1 * b), List.mem_map.mpr ⟨lit, mem, rfl⟩, ?_⟩
    change x lit.1.2 = lit.2 - lit.1.1 * b
    rw [← value]
    abel

private theorem lift_restrict (x : (F₂ × V) →ₗ[F₂] F₂) :
    lift (x pivot) (x.comp (LinearMap.inr F₂ F₂ V)) = x := by
  apply LinearMap.ext
  intro r
  rw [lift_formula]
  change r.1 * x pivot + x (0, r.2) = x r
  have first : (r.1, (0 : V)) = r.1 • pivot := by simp [pivot]
  have second : (r.1, (0 : V)) + (0, r.2) = r := by simp
  calc
    r.1 * x pivot + x (0, r.2) = x (r.1 • pivot + (0, r.2)) := by
      rw [map_add x, map_smul x]
      rfl
    _ = x r := congrArg x (by rw [← first, second])

theorem branch_exact (f : ClauseSet (F₂ × V)) (b : F₂) :
    (∃ x, Satisfied f x ∧ x pivot = b) ↔ ∃ y, Satisfied (substitute b f) y := by
  constructor
  · rintro ⟨x, sat, chosen⟩
    have agrees := lift_restrict x
    rw [chosen] at agrees
    exact ⟨_, (project_preserves_exactly b f _).mpr (agrees.symm ▸ sat)⟩
  · rintro ⟨x, sat⟩
    refine ⟨lift b x, (project_preserves_exactly b f x).mp sat, ?_⟩
    simp [lift_formula, pivot]

theorem binary_split_exact (f : ClauseSet (F₂ × V)) :
    (∃ x, Satisfied f x) ↔ (∃ x, Satisfied (substitute 0 f) x) ∨ (∃ x, Satisfied (substitute 1 f) x) := by
  constructor
  · rintro ⟨x, hx⟩
    have base := lift_restrict x
    rcases bit_cases (x pivot) with zero | one
    · rw [zero] at base
      exact Or.inl ⟨_, (project_preserves_exactly 0 f _).mpr (base.symm ▸ hx)⟩
    · rw [one] at base
      exact Or.inr ⟨_, (project_preserves_exactly 1 f _).mpr (base.symm ▸ hx)⟩
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · exact ⟨_, (project_preserves_exactly 0 f x).mp hx⟩
    · exact ⟨_, (project_preserves_exactly 1 f x).mp hx⟩

/-- Unit costs plus both child budgets fit when every branch strictly
    decreases the defect. Multiplying the budget pays any common per-node
    cost cap, including reading input and writing children. -/
def nodeBudget (d : Nat) : Nat := 2 ^ (d + 1) - 1

theorem charge_binary_split {d left right : Nat} (hLeft : left < d) (hRight : right < d) :
    1 + nodeBudget left + nodeBudget right ≤ nodeBudget d := by
  have l : 2 ^ (left + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
  have r : 2 ^ (right + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
  have lp : 0 < 2 ^ (left + 1) := Nat.two_pow_pos _
  have rp : 0 < 2 ^ (right + 1) := Nat.two_pow_pos _
  unfold nodeBudget
  rw [Nat.pow_succ 2 d]
  omega

end AffinePivotDefect

#print axioms AffinePivotDefect.defect_projection
#print axioms AffinePivotDefect.defect_projection_of_member
#print axioms AffinePivotDefect.defect_nonincreasing_under_erase
#print axioms AffinePivotDefect.binary_split_exact
#print axioms AffinePivotDefect.charge_binary_split
