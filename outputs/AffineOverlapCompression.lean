import AffinePairedEvaluation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Share the intersection of two affine systems before compiling their union.
Agreement leaves two private systems. A disagreement supplies a selector and
reduces the output to shared equations and selector-guarded equations. -/

namespace AffineOverlapCompression

open AffinePivotDefect AffineDecisionElimination AffinePairedCover AffinePairedEvaluation Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]

structure RowSystem (V : Type) [AddCommGroup V] [Module F₂ V] where
  rows : Submodule F₂ V
  values : rows →ₗ[F₂] F₂

def RowSystem.Accepts (system : RowSystem V) (x : Witness V) : Prop :=
  ∀ row : system.rows, x row.val = system.values row

def RowSystem.restrict (system : RowSystem V) (space : Submodule F₂ V)
    (inside : space ≤ system.rows) : RowSystem V :=
  ⟨space, system.values.comp (Submodule.inclusion inside)⟩

theorem accepts_restrict (system : RowSystem V) {space : Submodule F₂ V}
    (inside : space ≤ system.rows) {x : Witness V} (accepts : system.Accepts x) :
    (system.restrict space inside).Accepts x :=
  fun u => accepts (Submodule.inclusion inside u)

theorem accepts_of_sup (system : RowSystem V) {R S : Submodule F₂ V}
    (hR : R ≤ system.rows) (hS : S ≤ system.rows) (split : R ⊔ S = system.rows)
    (x : Witness V) (onR : (system.restrict R hR).Accepts x)
    (onS : (system.restrict S hS).Accepts x) : system.Accepts x := by
  intro row
  have memory : row.val ∈ R ⊔ S := split.symm ▸ row.property
  obtain ⟨a, ha, b, hb, sum⟩ := Submodule.mem_sup.mp memory
  let left : system.rows := ⟨a, hR ha⟩
  let right : system.rows := ⟨b, hS hb⟩
  have rowEq : left + right = row := Subtype.ext sum
  have first : x left.val = system.values left := onR ⟨a, ha⟩
  have second : x right.val = system.values right := onS ⟨b, hb⟩
  rw [← rowEq, map_add]
  change x (a + b) = system.values left + system.values right
  rw [map_add, ← first, ← second]

/-- Complete a shared row space to the whole row space using private rows. -/
theorem exists_private (whole common : Submodule F₂ V) (inside : common ≤ whole) :
    ∃ privateRows : Submodule F₂ V, privateRows ≤ whole ∧
      Disjoint common privateRows ∧ common ⊔ privateRows = whole := by
  let rel := common.comap whole.subtype
  obtain ⟨extra, complement⟩ := rel.exists_isCompl
  let ambient := extra.map whole.subtype
  have mapCommon : rel.map whole.subtype = common := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr inside]
  have allRows : common ⊔ ambient = whole := by
    rw [← mapCommon]
    change rel.map whole.subtype ⊔ extra.map whole.subtype = whole
    rw [← Submodule.map_sup, complement.sup_eq_top, ← LinearMap.range_eq_map,
      Submodule.range_subtype]
  refine ⟨ambient, ?_, ?_, allRows⟩
  · rintro _ ⟨u, _, rfl⟩
    exact u.property
  · rw [← mapCommon, disjoint_iff]
    change rel.map whole.subtype ⊓ extra.map whole.subtype = ⊥
    rw [← Submodule.map_inf whole.subtype whole.subtype_injective, complement.inf_eq_bot,
      Submodule.map_bot]

def overlap (left right : RowSystem V) : Submodule F₂ V := left.rows ⊓ right.rows

def leftOnOverlap (left right : RowSystem V) : RowSystem V :=
  left.restrict (overlap left right) inf_le_left

def rightOnOverlap (left right : RowSystem V) : RowSystem V :=
  right.restrict (overlap left right) inf_le_right

def difference (left right : RowSystem V) : overlap left right →ₗ[F₂] F₂ :=
  (show overlap left right →ₗ[F₂] F₂ from (leftOnOverlap left right).values) -
    (show overlap left right →ₗ[F₂] F₂ from (rightOnOverlap left right).values)

def agreement (left right : RowSystem V) : Submodule F₂ V :=
  (LinearMap.ker (difference left right)).map (overlap left right).subtype

theorem agreement_le_overlap (left right : RowSystem V) : agreement left right ≤ overlap left right := by
  rintro _ ⟨row, _, rfl⟩
  exact row.property

def shared (left right : RowSystem V) : RowSystem V :=
  left.restrict (agreement left right) ((agreement_le_overlap _ _).trans inf_le_left)

theorem overlap_agreement (left right : RowSystem V) (row : overlap left right)
    (inKernel : row ∈ LinearMap.ker (difference left right)) :
    (leftOnOverlap left right).values row = (rightOnOverlap left right).values row := by
  have zero := LinearMap.mem_ker.mp inKernel
  change (leftOnOverlap left right).values row - (rightOnOverlap left right).values row = 0 at zero
  exact sub_eq_zero.mp zero

theorem accepts_shared_right (left right : RowSystem V) (x : Witness V)
    (accepted : right.Accepts x) : (shared left right).Accepts x := by
  intro c
  obtain ⟨row, inKernel, same⟩ := c.property
  have eq : (⟨row.val, ⟨row, inKernel, rfl⟩⟩ : agreement left right) = c := Subtype.ext same
  rw [← eq]
  exact (accepts_restrict right (space := overlap left right) inf_le_right accepted row).trans
    (overlap_agreement left right row inKernel).symm

theorem agreement_rank_of_difference_ne_zero [FiniteDimensional F₂ V] (left right : RowSystem V)
    (disagrees : difference left right ≠ 0) :
    finrank F₂ (agreement left right) + 1 = finrank F₂ (overlap left right) := by
  unfold agreement
  rw [Submodule.finrank_map_subtype_eq]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero disagrees

theorem exists_selector (left right : RowSystem V) (disagrees : difference left right ≠ 0) :
    ∃ row : overlap left right, difference left right row = 1 := by
  by_contra absent
  apply disagrees
  ext row
  exact (bit_cases (difference left right row)).resolve_right (fun hit => absent ⟨row, hit⟩)

private theorem accepts_overlap_from_selector (left right : RowSystem V)
    (system : RowSystem V) (sameRows : system.rows = overlap left right)
    (x : Witness V) (selector : overlap left right)
    (hit : difference left right selector = 1)
    (onKernel : ∀ row : overlap left right, row ∈ LinearMap.ker (difference left right) →
      x row.val = system.values ⟨row.val, sameRows.symm ▸ row.property⟩)
    (onSelector : x selector.val = system.values ⟨selector.val, sameRows.symm ▸ selector.property⟩) :
    system.Accepts x := by
  intro row
  let target : overlap left right := ⟨row.val, sameRows ▸ row.property⟩
  let d := difference left right target
  let residue := target - d • selector
  have inKernel : residue ∈ LinearMap.ker (difference left right) := by
    change difference left right (target - d • selector) = 0
    rw [map_sub, map_smul, hit, smul_eq_mul, mul_one, sub_self]
  let u : system.rows := ⟨residue.val, sameRows.symm ▸ residue.property⟩
  let key : system.rows := ⟨selector.val, sameRows.symm ▸ selector.property⟩
  have expand : u + d • key = row := by
    apply Subtype.ext
    change (row.val - d • selector.val) + d • selector.val = row.val
    exact sub_add_cancel _ _
  have first : x u.val = system.values u := onKernel residue inKernel
  change x key.val = system.values key at onSelector
  rw [← expand, map_add, map_smul]
  change x (u.val + d • key.val) = system.values u + d • system.values key
  rw [map_add, map_smul, first, onSelector]

theorem selector_union_exact (left right : RowSystem V) {L R : Submodule F₂ V}
    (leftIn : L ≤ left.rows) (rightIn : R ≤ right.rows)
    (leftSplit : overlap left right ⊔ L = left.rows)
    (rightSplit : overlap left right ⊔ R = right.rows)
    (selector : overlap left right) (key : difference left right selector = 1)
    (x : Witness V) :
    (left.Accepts x ∨ right.Accepts x) ↔ (shared left right).Accepts x ∧
      (x selector.val = (leftOnOverlap left right).values selector →
        (left.restrict L leftIn).Accepts x) ∧
      (x selector.val = (rightOnOverlap left right).values selector →
        (right.restrict R rightIn).Accepts x) := by
  let a := (leftOnOverlap left right).values selector
  let b := (rightOnOverlap left right).values selector
  have distinct : a ≠ b := by
    intro same
    change a - b = 1 at key
    rw [same, sub_self] at key
    exact zero_ne_one key
  constructor
  · rintro (l | r)
    · refine ⟨accepts_restrict _ _ l, fun _ => accepts_restrict _ leftIn l, fun other => ?_⟩
      exact False.elim (distinct ((l (Submodule.inclusion inf_le_left selector)).symm.trans other))
    · refine ⟨accepts_shared_right left right x r, fun other => ?_, fun _ => accepts_restrict _ rightIn r⟩
      exact False.elim (distinct (other.symm.trans (r (Submodule.inclusion inf_le_right selector))))
  · rintro ⟨common, leftWhen, rightWhen⟩
    have known (row : overlap left right) (inKernel : row ∈ LinearMap.ker (difference left right)) :
        x row.val = (leftOnOverlap left right).values row :=
      common ⟨row.val, ⟨row, inKernel, rfl⟩⟩
    have option : x selector.val = a ∨ x selector.val = b := by
      rcases bit_cases (x selector.val) with x₀ | x₁ <;>
        rcases bit_cases a with a₀ | a₁ <;>
        rcases bit_cases b with b₀ | b₁ <;> simp_all
    rcases option with l | r
    · refine Or.inl (accepts_of_sup left inf_le_left leftIn leftSplit x ?_ (leftWhen l))
      exact accepts_overlap_from_selector left right (leftOnOverlap left right) rfl x selector key known l
    · refine Or.inr (accepts_of_sup right inf_le_right rightIn rightSplit x ?_ (rightWhen r))
      apply accepts_overlap_from_selector left right (rightOnOverlap left right) rfl x selector key
        (fun row h => (known row h).trans (overlap_agreement left right row h))
      exact r

theorem agreeing_union_exact (left right : RowSystem V) {L R : Submodule F₂ V}
    (leftIn : L ≤ left.rows) (rightIn : R ≤ right.rows)
    (leftSplit : overlap left right ⊔ L = left.rows)
    (rightSplit : overlap left right ⊔ R = right.rows)
    (agrees : difference left right = 0) (x : Witness V) :
    (left.Accepts x ∨ right.Accepts x) ↔ (leftOnOverlap left right).Accepts x ∧
      ((left.restrict L leftIn).Accepts x ∨ (right.restrict R rightIn).Accepts x) := by
  have common (row : overlap left right) :
      (leftOnOverlap left right).values row = (rightOnOverlap left right).values row :=
    overlap_agreement left right row (by simp [agrees])
  constructor
  · rintro (l | r)
    · exact ⟨accepts_restrict left _ l, Or.inl (accepts_restrict left leftIn l)⟩
    · have both : (rightOnOverlap left right).Accepts x := accepts_restrict right _ r
      exact ⟨fun row => (both row).trans (common row).symm, Or.inr (accepts_restrict right rightIn r)⟩
  · rintro ⟨holds, l | r⟩
    · exact Or.inl (accepts_of_sup left inf_le_left leftIn leftSplit x holds l)
    · exact Or.inr (accepts_of_sup right inf_le_right rightIn rightSplit x
        (fun row => (holds row).trans (common row)) r)

section Compile

variable [FiniteDimensional F₂ V]

noncomputable def basisRows (system : RowSystem V) :
    Fin (finrank F₂ system.rows) → V × F₂ :=
  let basis := Module.finBasis F₂ system.rows
  fun i => ((basis i).val, system.values (basis i))

theorem accepts_iff_syndrome_zero (system : RowSystem V) (x : Witness V) :
    system.Accepts x ↔ syndrome (basisRows system) x = 0 := by
  constructor
  · intro holds
    funext i
    exact sub_eq_zero.mpr (holds (Module.finBasis F₂ system.rows i))
  · intro zero
    have equal : x.comp system.rows.subtype = system.values := by
      apply (Module.finBasis F₂ system.rows).ext
      intro i
      exact sub_eq_zero.mp (congrFun zero i)
    exact fun row => LinearMap.congr_fun equal row

private theorem unique_bit (a b : F₂) : a ≠ 1 - b ↔ a = b := by
  rcases bit_cases a with a₀ | a₁ <;> rcases bit_cases b with b₀ | b₁ <;>
    simp only [*] <;> decide

noncomputable def units (system : RowSystem V) : List (Equations V) :=
  List.ofFn fun i => [((basisRows system i).1, 1 - (basisRows system i).2)]

noncomputable def guardedUnits (selector : V × F₂) (system : RowSystem V) : List (Equations V) :=
  List.ofFn fun i => [selector, ((basisRows system i).1, 1 - (basisRows system i).2)]

@[simp] theorem units_length (system : RowSystem V) :
    (units system).length = finrank F₂ system.rows := by simp [units]

@[simp] theorem guardedUnits_length (selector : V × F₂) (system : RowSystem V) :
    (guardedUnits selector system).length = finrank F₂ system.rows := by simp [guardedUnits]

theorem units_exact (system : RowSystem V) (x : Witness V) :
    Admits (units system) x ↔ system.Accepts x := by
  rw [accepts_iff_syndrome_zero, funext_iff]
  unfold Admits units
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    holds_cons, holds_nil, and_true, unique_bit, syndrome, Pi.zero_apply, sub_eq_zero]

theorem guardedUnits_exact (selector : V × F₂) (system : RowSystem V) (x : Witness V) :
    Admits (guardedUnits selector system) x ↔ x selector.1 = selector.2 → system.Accepts x := by
  rw [accepts_iff_syndrome_zero, funext_iff]
  unfold Admits guardedUnits
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    holds_cons, holds_nil, and_true, not_and, unique_bit, syndrome, Pi.zero_apply, sub_eq_zero]
  exact forall_comm

omit [FiniteDimensional F₂ V] in
private theorem admits_append (a b : List (Equations V)) (x : Witness V) :
    Admits (a ++ b) x ↔ Admits a x ∧ Admits b x := by
  unfold Admits
  exact List.forall_mem_append

/-- A conflicting shared row makes the branch choice observable. The exact
    output has one clause per dimension of the combined row span minus one. -/
theorem conflicting_overlap_compress (left right : RowSystem V)
    (disagrees : difference left right ≠ 0) :
    ∃ output : List (Equations V),
      output.length + 1 = finrank F₂ ↥(left.rows ⊔ right.rows) ∧
      (∀ clause ∈ output, clause.length ≤ 2) ∧
      ∀ x, Admits output x ↔ left.Accepts x ∨ right.Accepts x := by
  let T := overlap left right
  obtain ⟨L, hL, apartL, splitL⟩ := exists_private left.rows T inf_le_left
  obtain ⟨R, hR, apartR, splitR⟩ := exists_private right.rows T inf_le_right
  obtain ⟨selector, key⟩ := exists_selector left right disagrees
  let l := guardedUnits (selector.val, (leftOnOverlap left right).values selector)
    (left.restrict L hL)
  let r := guardedUnits (selector.val, (rightOnOverlap left right).values selector)
    (right.restrict R hR)
  refine ⟨units (shared left right) ++ (l ++ r), ?_, ?_, ?_⟩
  · simp only [List.length_append, units_length, l, r, guardedUnits_length]
    have commonDim := agreement_rank_of_difference_ne_zero left right disagrees
    have leftDim := Submodule.finrank_sup_add_finrank_inf_eq T L
    have rightDim := Submodule.finrank_sup_add_finrank_inf_eq T R
    have totalDim := Submodule.finrank_sup_add_finrank_inf_eq left.rows right.rows
    rw [splitL, apartL.eq_bot, finrank_bot, add_zero] at leftDim
    rw [splitR, apartR.eq_bot, finrank_bot, add_zero] at rightDim
    change finrank F₂ (agreement left right) + (finrank F₂ L + finrank F₂ R) + 1 =
      finrank F₂ ↥(left.rows ⊔ right.rows)
    change finrank F₂ ↥(left.rows ⊔ right.rows) + finrank F₂ T = _ at totalDim
    change finrank F₂ (agreement left right) + 1 = finrank F₂ T at commonDim
    omega
  · intro clause h
    simp only [List.mem_append, l, r, units, guardedUnits, List.mem_ofFn] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  · intro x
    simp only [admits_append, units_exact, l, r, guardedUnits_exact]
    exact (selector_union_exact left right hL hR splitL splitR selector key x).symm

def pairedCap (p q : Nat) : Nat :=
  if p = 0 ∨ q = 0 then 0 else 5 * (p + q + Nat.clog 2 (p + q) - 2)

private theorem private_tests (p q : Nat) :
    ∃ checks : List (TestPair p q), checks.length ≤ pairedCap p q ∧ CoversPairs checks := by
  by_cases empty : p = 0 ∨ q = 0
  · refine ⟨[], by simp [pairedCap, empty], fun x y hx hy => ?_⟩
    rcases empty with hp | hq
    · subst p
      exact False.elim (hx (funext fun i => Fin.elim0 i))
    · subst q
      exact False.elim (hy (funext fun i => Fin.elim0 i))
  · obtain ⟨checks, size, coverage⟩ := binary_linear_paired_cover
      (Nat.pos_of_ne_zero (fun zero => empty (Or.inl zero)))
      (Nat.pos_of_ne_zero (fun zero => empty (Or.inr zero)))
    exact ⟨checks, by simpa [pairedCap, empty] using size, coverage⟩

/-- Agreement retains the common system once and compresses only the two
    complementary row spaces. -/
theorem agreeing_overlap_compress (left right : RowSystem V)
    (agrees : difference left right = 0) :
    ∃ output : List (Equations V),
      output.length ≤ finrank F₂ (overlap left right) +
        pairedCap (finrank F₂ left.rows - finrank F₂ (overlap left right))
          (finrank F₂ right.rows - finrank F₂ (overlap left right)) ∧
      (∀ clause ∈ output, clause.length ≤ 2) ∧
      ∀ x, Admits output x ↔ left.Accepts x ∨ right.Accepts x := by
  let T := overlap left right
  obtain ⟨L, hL, apartL, splitL⟩ := exists_private left.rows T inf_le_left
  obtain ⟨R, hR, apartR, splitR⟩ := exists_private right.rows T inf_le_right
  have leftDim := Submodule.finrank_sup_add_finrank_inf_eq T L
  have rightDim := Submodule.finrank_sup_add_finrank_inf_eq T R
  rw [splitL, apartL.eq_bot, finrank_bot, add_zero] at leftDim
  rw [splitR, apartR.eq_bot, finrank_bot, add_zero] at rightDim
  let leftRows := left.restrict L hL
  let rightRows := right.restrict R hR
  obtain ⟨tests, size, cover⟩ := private_tests (finrank F₂ leftRows.rows) (finrank F₂ rightRows.rows)
  let privateClauses := compilePairs (basisRows leftRows) (basisRows rightRows) tests
  refine ⟨units (leftOnOverlap left right) ++ privateClauses, ?_, ?_, ?_⟩
  · rw [List.length_append, units_length]
    change finrank F₂ T + privateClauses.length ≤ _
    rw [show finrank F₂ left.rows - finrank F₂ T = finrank F₂ L by omega,
      show finrank F₂ right.rows - finrank F₂ T = finrank F₂ R by omega]
    apply Nat.add_le_add_left
    exact (compilePairs_length (basisRows leftRows) (basisRows rightRows) tests).trans_le size
  · intro clause member
    rcases List.mem_append.mp member with common | remaining
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp common
      simp
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp remaining
      simp
  · intro x
    unfold privateClauses
    rw [admits_append, units_exact, compilePairs_exact _ _ tests cover,
      ← accepts_iff_syndrome_zero leftRows, ← accepts_iff_syndrome_zero rightRows]
    exact (agreeing_union_exact left right hL hR splitL splitR agrees x).symm

end Compile

end AffineOverlapCompression

#print axioms AffineOverlapCompression.selector_union_exact
#print axioms AffineOverlapCompression.conflicting_overlap_compress
#print axioms AffineOverlapCompression.agreeing_overlap_compress
