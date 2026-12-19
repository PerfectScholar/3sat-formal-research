import AffinePivotDefect
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finset.Powerset

/-! Exact elimination of the non-selector directions of guarded affine
equations. Minimal zero-sum projected supports characterize the profile. -/

namespace AffineCircuitProfile

open AffinePivotDefect Module Finset
open scoped BigOperators

variable {I W V : Type} [AddCommGroup W] [Module F₂ W] [AddCommGroup V] [Module F₂ V]

def Circuit [DecidableEq I] (rows : I → W) (support : Finset I) : Prop :=
  support.Nonempty ∧ (∑ i ∈ support, rows i) = 0 ∧
    ∀ proper ⊂ support, proper.Nonempty → (∑ i ∈ proper, rows i) ≠ 0

private theorem combination_support [Fintype I] [DecidableEq I] (rows : I → W) (a : I → F₂) :
    Fintype.linearCombination F₂ rows a = ∑ i ∈ (univ.filter fun i => a i ≠ 0), rows i := by
  rw [Fintype.linearCombination_apply]
  have h : (∑ i ∈ (univ.filter fun i => a i ≠ 0), a i • rows i) =
      ∑ i : I, a i • rows i := by
    apply sum_subset (filter_subset _ _)
    intro i _ unused
    have zero : a i = 0 := by simpa only [mem_filter, mem_univ, true_and, not_not] using unused
    rw [zero, zero_smul]
  rw [← h]
  refine sum_congr rfl fun i member => ?_
  rw [(bit_cases (a i)).resolve_left (mem_filter.mp member).2, one_smul]

/-- A binary linear system has a solution precisely when every zero-sum
    subset of its rows also has a zero sum of prescribed values. -/
theorem solves_iff_zero_sums [Fintype I] [DecidableEq I] (rows : I → W) (target : I → F₂) :
    (∃ w : Dual F₂ W, ∀ i, w (rows i) = target i) ↔
      ∀ support : Finset I, (∑ i ∈ support, rows i) = 0 → (∑ i ∈ support, target i) = 0 := by
  constructor
  · rintro ⟨w, fit⟩ support relation
    have projected := congrArg w relation
    simpa only [map_sum, map_zero, fit] using projected
  · intro good
    let rowMap := Fintype.linearCombination F₂ rows
    let valueMap := Fintype.linearCombination F₂ target
    have sameKernel : LinearMap.ker rowMap ≤ LinearMap.ker valueMap := by
      intro a zeros
      have zero := LinearMap.mem_ker.mp zeros
      apply LinearMap.mem_ker.mpr
      change Fintype.linearCombination F₂ rows a = 0 at zero
      change Fintype.linearCombination F₂ target a = 0
      rw [combination_support] at zero ⊢
      exact good _ zero
    let qValue := (LinearMap.ker rowMap).liftQ valueMap sameKernel
    let onRange := qValue.comp rowMap.quotKerEquivRange.symm.toLinearMap
    obtain ⟨w, agrees⟩ := Subspace.dualRestrict_surjective (W := LinearMap.range rowMap) onRange
    have evaluates (a : I → F₂) : w (rowMap a) = valueMap a := by
      let r : LinearMap.range rowMap := ⟨rowMap a, ⟨a, rfl⟩⟩
      have h := LinearMap.congr_fun agrees r
      have lifted : rowMap.quotKerEquivRange.symm r = (LinearMap.ker rowMap).mkQ a :=
        LinearMap.quotKerEquivRange_symm_apply_image rowMap a r.property
      calc
        w (rowMap a) = qValue (rowMap.quotKerEquivRange.symm r) := h
        _ = qValue ((LinearMap.ker rowMap).mkQ a) := congrArg qValue lifted
        _ = valueMap a := rfl
    refine ⟨w, fun i => ?_⟩
    have h := evaluates (Pi.single i 1)
    simpa [rowMap, valueMap, Fintype.linearCombination_apply, Pi.single_apply,
      Finset.sum_ite_eq'] using h

omit [Module F₂ W] in
/-- A contradictory dependency contains a contradictory minimal dependency.
    A smaller dependency with zero parity can be removed from the support. -/
theorem bad_sum_contains_circuit [DecidableEq I] (rows : I → W) (target : I → F₂)
    (support : Finset I) (zero : (∑ i ∈ support, rows i) = 0)
    (bad : (∑ i ∈ support, target i) ≠ 0) :
    ∃ c ⊆ support, Circuit rows c ∧ (∑ i ∈ c, target i) ≠ 0 := by
  revert zero bad
  refine support.strongInductionOn ?_
  intro support ih zero bad
  have used : support.Nonempty := by
    by_contra! empty
    rw [empty, sum_empty] at bad
    exact bad rfl
  by_cases circuit : Circuit rows support
  · exact ⟨support, Subset.rfl, circuit, bad⟩
  · have smaller : ∃ c ⊂ support, c.Nonempty ∧ (∑ i ∈ c, rows i) = 0 := by
      by_contra! none
      exact circuit ⟨used, zero, none⟩
    obtain ⟨part, strict, nonempty, shrinks⟩ := smaller
    have inside := strict.subset
    by_cases odd : (∑ i ∈ part, target i) = 0
    · have complementSmall : support \ part ⊂ support := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun same => ?_⟩
        obtain ⟨i, present⟩ := nonempty
        have belongs : i ∈ support \ part := same.symm ▸ inside present
        exact (mem_sdiff.mp belongs).2 present
      have zeroComplement : (∑ i ∈ support \ part, rows i) = 0 := by
        have h := sum_sdiff (f := rows) inside
        rwa [shrinks, add_zero, zero] at h
      have badComplement : (∑ i ∈ support \ part, target i) ≠ 0 := by
        have h := sum_sdiff (f := target) inside
        rw [odd, add_zero] at h
        exact fun even => bad (h.symm.trans even)
      obtain ⟨c, cs, minimal, conflict⟩ :=
        ih (support \ part) complementSmall zeroComplement badComplement
      exact ⟨c, cs.trans sdiff_subset, minimal, conflict⟩
    · obtain ⟨c, cs, minimal, conflict⟩ := ih part strict shrinks odd
      exact ⟨c, cs.trans inside, minimal, conflict⟩

/-- For a fixed signature, a basis and the coordinates of the other active
    rows suffice. There is one parity test per nonbasis index. -/
theorem solves_iff_basis_checks [Fintype I] [DecidableEq I] (rows : I → W) (target : I → F₂)
    (basis : Finset I) (independent : LinearIndependent F₂ (fun i : basis => rows i.val))
    (coordinates : I → basis → F₂)
    (rebuild : ∀ i, i ∉ basis → (∑ j : basis, coordinates i j • rows j.val) = rows i) :
    (∃ w : Dual F₂ W, ∀ i, w (rows i) = target i) ↔
      ∀ i, i ∉ basis → (∑ j : basis, coordinates i j * target j.val) = target i := by
  classical
  have fromBasis (w : Dual F₂ W) (fits : ∀ j : basis, w (rows j.val) = target j.val)
      (i : I) (outside : i ∉ basis) :
      w (rows i) = ∑ j : basis, coordinates i j * target j.val := by
    rw [← rebuild i outside, map_sum]
    exact sum_congr rfl (fun j _ => by rw [map_smul, fits]; rfl)
  constructor
  · rintro ⟨w, solved⟩ i absent
    exact (fromBasis w (fun j => solved j.val) i absent).symm.trans (solved i)
  · intro verified
    let chosen := Module.Basis.span independent
    let prescribed := chosen.constr F₂ (fun j : basis => target j.val)
    let w := Subspace.dualLift _ prescribed
    have fits (j : basis) : w (rows j.val) = target j.val := by
      have rowEq : (chosen j).val = rows j.val := by simp [chosen, Basis.span_apply]
      rw [← rowEq]
      change Subspace.dualLift _ prescribed (chosen j).val = target j.val
      rw [Subspace.dualLift_of_subtype]
      exact chosen.constr_basis F₂ _ j
    refine ⟨w, fun i => ?_⟩
    by_cases belongs : i ∈ basis
    · exact fits ⟨i, belongs⟩
    · exact (fromBasis w fits i belongs).trans (verified i belongs)

/-- A circuit cannot cross blocks when linear projections recover the
    contribution from each block separately. -/
theorem circuit_confined [DecidableEq I] {J : Type} [DecidableEq J]
    (rows : I → W) (label : I → J) (project : J → W →ₗ[F₂] W)
    (extracts : ∀ d i, project d (rows i) = if label i = d then rows i else 0)
    (c : Finset I) (minimal : Circuit rows c) :
    ∃ d, ∀ i ∈ c, label i = d := by
  obtain ⟨⟨first, present⟩, zero, smaller⟩ := minimal
  let d := label first
  let part := c.filter fun i => label i = d
  have nonempty : part.Nonempty := ⟨first, mem_filter.mpr ⟨present, rfl⟩⟩
  have sub : part ⊆ c := filter_subset _ _
  have localZero : (∑ i ∈ part, rows i) = 0 := by
    have mapped := congrArg (project d) zero
    simp only [map_sum, map_zero, extracts, ← sum_filter] at mapped
    exact mapped
  have whole : part = c := by
    by_contra smallerPart
    exact smaller part (Finset.ssubset_iff_subset_ne.mpr ⟨sub, smallerPart⟩) nonempty localZero
  refine ⟨d, fun i member => ?_⟩
  have used : i ∈ part := whole.symm ▸ member
  exact (mem_filter.mp used).2

/-- Removing one row from a circuit leaves independent rows even if distinct
    equation indices carried identical forms originally. -/
theorem circuit_erase_independent [DecidableEq I] (rows : I → W) (c : Finset I) (e : I)
    (present : e ∈ c) (minimal : Circuit rows c) :
    LinearIndependent F₂ (fun i : c.erase e => rows i.val) := by
  apply linearIndependent_iff'.mpr
  intro s coefficients relation i member
  by_contra nonzero
  let selected := s.filter fun j => coefficients j ≠ 0
  let support := selected.image Subtype.val
  have sub : support ⊆ c := by
    intro j inSupport
    obtain ⟨tagged, _, rfl⟩ := mem_image.mp inSupport
    exact (mem_erase.mp tagged.property).2
  have excludes : e ∉ support := by
    rintro inSupport
    obtain ⟨tagged, _, identity⟩ := mem_image.mp inSupport
    exact (mem_erase.mp tagged.property).1 identity
  have strict : support ⊂ c := Finset.ssubset_iff_subset_ne.mpr
    ⟨sub, fun identity => excludes (identity.symm ▸ present)⟩
  have nonempty : support.Nonempty := ⟨i.val, mem_image.mpr ⟨i,
    mem_filter.mpr ⟨member, nonzero⟩, rfl⟩⟩
  have total : (∑ j ∈ selected, coefficients j • rows j.val) = 0 := by
    calc
      _ = ∑ j ∈ s, coefficients j • rows j.val := by
        apply sum_subset (filter_subset _ _)
        intro j inSet missing
        have zero : coefficients j = 0 := by
          by_contra u
          exact missing (mem_filter.mpr ⟨inSet, u⟩)
        rw [zero, zero_smul]
      _ = 0 := relation
  apply minimal.2.2 support strict nonempty
  unfold support
  rw [sum_image (fun _ _ _ _ equal => Subtype.ext equal)]
  rw [← total]
  refine sum_congr rfl fun j present => ?_
  rw [(bit_cases (coefficients j)).resolve_left (mem_filter.mp present).2, one_smul]

theorem circuit_card_le_rank_succ [DecidableEq I] [FiniteDimensional F₂ W] (rows : I → W)
    (c : Finset I) (minimal : Circuit rows c) :
    c.card ≤ finrank F₂ W + 1 := by
  obtain ⟨e, present⟩ := minimal.1
  have independent := circuit_erase_independent rows c e present minimal
  have bound := independent.fintype_card_le_finrank
  simpa only [Fintype.card_coe, card_erase_add_one present] using Nat.add_le_add_right bound 1

section Guarded

variable (retained : Submodule F₂ V)

structure Equation where
  guard : Option (retained × F₂)
  row : V
  target : F₂

def Active (signature : Dual F₂ retained) (spec : Equation retained) : Prop :=
  match spec.guard with
  | none => True
  | some (row, value) => signature row = value

def Extendible (formula : I → Equation retained) (signature : Dual F₂ retained) : Prop :=
  ∃ assignment : Dual F₂ V, retained.dualRestrict assignment = signature ∧
    ∀ i, Active retained signature (formula i) → assignment (formula i).row = (formula i).target

def rowInQuotient (formula : I → Equation retained) (i : I) : V ⧸ retained :=
  retained.mkQ (formula i).row

noncomputable def adjusted (formula : I → Equation retained)
    (signature : Dual F₂ retained) (i : I) : F₂ :=
  (formula i).target - Subspace.dualLift retained signature (formula i).row

theorem quotient_exact (formula : I → Equation retained) (signature : Dual F₂ retained) :
    Extendible retained formula signature ↔ ∃ residual : Dual F₂ (V ⧸ retained),
      ∀ i, Active retained signature (formula i) →
        residual (rowInQuotient retained formula i) = adjusted retained formula signature i := by
  let base := Subspace.dualLift retained signature
  have baseOnRetained : retained.dualRestrict base = signature :=
    Subspace.dualRestrict_leftInverse retained signature
  constructor
  · rintro ⟨w, restricts, good⟩
    have kernel : retained ≤ LinearMap.ker (w - base) := by
      intro v membership
      have first := LinearMap.congr_fun restricts ⟨v, membership⟩
      have second := LinearMap.congr_fun baseOnRetained ⟨v, membership⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (first.trans second.symm))
    refine ⟨retained.liftQ (w - base) kernel, fun i active => ?_⟩
    rw [rowInQuotient, Submodule.mkQ_apply, Submodule.liftQ_apply]
    change w (formula i).row - base (formula i).row = (formula i).target - base (formula i).row
    rw [good i active]
  · rintro ⟨residual, good⟩
    let w := base + residual.comp retained.mkQ
    refine ⟨w, ?_, fun i active => ?_⟩
    · ext b
      have z : retained.mkQ b.val = 0 := (Submodule.Quotient.mk_eq_zero retained).mpr b.property
      change base b.val + residual (retained.mkQ b.val) = signature b
      rw [z, map_zero, add_zero]
      exact LinearMap.congr_fun baseOnRetained b
    · have right := good i active
      change residual (retained.mkQ (formula i).row) =
        (formula i).target - base (formula i).row at right
      change base (formula i).row + residual (retained.mkQ (formula i).row) = (formula i).target
      rw [right, add_sub_cancel]

section Finite

variable [Fintype I] [DecidableEq I]

omit [Fintype I] in
private theorem sum_image_val (active : I → Prop) (items : Finset {i // active i})
    {M : Type} [AddCommMonoid M] (values : I → M) :
    ∑ i ∈ items.image Subtype.val, values i = ∑ i ∈ items, values i.val := by
  rw [sum_image]
  exact fun _ _ _ _ equal => Subtype.ext equal

theorem infeasible_iff_circuit (formula : I → Equation retained)
    (signature : Dual F₂ retained) :
    ¬ Extendible retained formula signature ↔
      ∃ c : Finset I, Circuit (rowInQuotient retained formula) c ∧
        (∀ i ∈ c, Active retained signature (formula i)) ∧
        (∑ i ∈ c, adjusted retained formula signature i) ≠ 0 := by
  classical
  rw [quotient_exact]
  constructor
  · intro no
    let Live := {i : I // Active retained signature (formula i)}
    let rows : Live → V ⧸ retained := fun i => rowInQuotient retained formula i.val
    let values : Live → F₂ := fun i => adjusted retained formula signature i.val
    have notSolves : ¬ ∃ w : Dual F₂ (V ⧸ retained), ∀ i, w (rows i) = values i := by
      rintro ⟨w, solved⟩
      exact no ⟨w, fun i h => solved ⟨i, h⟩⟩
    rw [solves_iff_zero_sums] at notSolves
    push Not at notSolves
    obtain ⟨s, relation, conflict⟩ := notSolves
    let c := s.image Subtype.val
    have active (i : I) (present : i ∈ c) : Active retained signature (formula i) := by
      obtain ⟨x, _, rfl⟩ := mem_image.mp present
      exact x.property
    have zeroC : (∑ i ∈ c, rowInQuotient retained formula i) = 0 := by
      unfold c
      rw [sum_image_val]
      exact relation
    have badC : (∑ i ∈ c, adjusted retained formula signature i) ≠ 0 := by
      unfold c
      rw [sum_image_val]
      exact conflict
    obtain ⟨circuit, included, minimal, bad⟩ := bad_sum_contains_circuit _ _ c zeroC badC
    exact ⟨circuit, minimal, fun i present => active i (included present), bad⟩
  · rintro ⟨c, ⟨_, relation, _⟩, active, bad⟩ ⟨residual, solved⟩
    apply bad
    have h := congrArg residual relation
    rw [map_sum, map_zero] at h
    rw [← h]
    exact sum_congr rfl (fun i member => (solved i (active i member)).symm)

omit [Fintype I] [DecidableEq I] in
private theorem retained_sum (formula : I → Equation retained) (c : Finset I)
    (zero : (∑ i ∈ c, rowInQuotient retained formula i) = 0) :
    (∑ i ∈ c, (formula i).row) ∈ retained := by
  apply (Submodule.Quotient.mk_eq_zero retained).mp
  rw [← Submodule.mkQ_apply, map_sum]
  exact zero

def parityRow (formula : I → Equation retained) (c : Finset I)
    (zero : (∑ i ∈ c, rowInQuotient retained formula i) = 0) : retained :=
  ⟨∑ i ∈ c, (formula i).row, retained_sum retained formula c zero⟩

omit [Fintype I] [DecidableEq I] in
private theorem adjusted_sum (formula : I → Equation retained) (signature : Dual F₂ retained)
    (c : Finset I) (zero : (∑ i ∈ c, rowInQuotient retained formula i) = 0) :
    (∑ i ∈ c, adjusted retained formula signature i) =
      (∑ i ∈ c, (formula i).target) - signature (parityRow retained formula c zero) := by
  unfold adjusted
  rw [Finset.sum_sub_distrib, ← map_sum]
  exact congrArg (fun e => (∑ i ∈ c, (formula i).target) - e)
    (Subspace.dualLift_of_subtype (parityRow retained formula c zero))

noncomputable def conflictClause (formula : I → Equation retained) (c : Finset I)
    (zero : (∑ i ∈ c, rowInQuotient retained formula i) = 0) : Clause retained :=
  (parityRow retained formula c zero, ∑ i ∈ c, (formula i).target) ::
    c.toList.filterMap (fun i => (formula i).guard.map fun (row, value) => (row, 1 - value))

private theorem bit_opposite (value required : F₂) : value = 1 - required ↔ value ≠ required := by
  rcases bit_cases value with a | a <;> rcases bit_cases required with b | b <;>
    simp only [a, b] <;> decide

theorem clause_exact (formula : I → Equation retained) (signature : Dual F₂ retained)
    (c : Finset I) (zero : (∑ i ∈ c, rowInQuotient retained formula i) = 0) :
    (∃ lit ∈ conflictClause retained formula c zero, signature lit.1 = lit.2) ↔
      (∀ i ∈ c, Active retained signature (formula i)) →
        (∑ i ∈ c, adjusted retained formula signature i) = 0 := by
  classical
  rw [adjusted_sum retained formula signature c zero, sub_eq_zero]
  constructor
  · rintro ⟨lit, present, valid⟩ allActive
    rcases List.mem_cons.mp present with rfl | guardLiteral
    · exact valid.symm
    · obtain ⟨i, inList, produced⟩ := List.mem_filterMap.mp guardLiteral
      have status := allActive i (Finset.mem_toList.mp inList)
      cases found : (formula i).guard with
      | none => simp [found] at produced
      | some g =>
        obtain ⟨row, bit⟩ := g
        have isActive : signature row = bit := by simpa [Active, found] using status
        have litEq : (row, 1 - bit) = lit := by simpa [found] using produced
        rw [← litEq] at valid
        exact False.elim ((bit_opposite _ _).mp valid isActive)
  · intro valid
    by_cases allActive : ∀ i ∈ c, Active retained signature (formula i)
    · exact ⟨_, List.mem_cons_self, (valid allActive).symm⟩
    · push Not at allActive
      obtain ⟨i, member, off⟩ := allActive
      cases found : (formula i).guard with
      | none => simp [Active, found] at off
      | some g =>
        obtain ⟨row, bit⟩ := g
        have offBit : signature row ≠ bit := by simpa [Active, found] using off
        refine ⟨(row, 1 - bit), List.mem_cons_of_mem _ (List.mem_filterMap.mpr ?_),
          (bit_opposite _ _).mpr offBit⟩
        exact ⟨i, Finset.mem_toList.mpr member, by simp [found]⟩

noncomputable def profile (formula : I → Equation retained) : ClauseSet retained := by
  classical
  exact (univ.powerset.filter (Circuit (rowInQuotient retained formula))).toList.attach.map
    (fun c => conflictClause retained formula c.val
      ((mem_filter.mp (Finset.mem_toList.mp c.property)).2).2.1)

/-- One affine clause per projected circuit gives the exact extension
    relation on all selectors, with both guarded and unguarded equations. -/
theorem profile_exact (formula : I → Equation retained) (signature : Dual F₂ retained) :
    Satisfied (profile retained formula) signature ↔ Extendible retained formula signature := by
  classical
  constructor
  · intro profileFits
    by_contra no
    obtain ⟨c, minimal, active, inconsistent⟩ :=
      (infeasible_iff_circuit retained formula signature).mp no
    have belongs : c ∈ (univ.powerset.filter (Circuit (rowInQuotient retained formula))).toList :=
      Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), minimal⟩)
    let part : {u // u ∈ (univ.powerset.filter (Circuit (rowInQuotient retained formula))).toList} :=
      ⟨c, belongs⟩
    have inProfile : conflictClause retained formula c minimal.2.1 ∈ profile retained formula :=
      List.mem_map.mpr ⟨part, by simp, rfl⟩
    exact inconsistent ((clause_exact retained formula signature c minimal.2.1).mp
      (profileFits _ inProfile) active)
  · intro liftable clause inProfile
    obtain ⟨part, _, rfl⟩ := List.mem_map.mp inProfile
    have circuit := (mem_filter.mp (Finset.mem_toList.mp part.property)).2
    apply (clause_exact retained formula signature part.val circuit.2.1).mpr
    intro active
    by_contra contradiction
    exact (infeasible_iff_circuit retained formula signature).mpr
      ⟨part.val, circuit, active, contradiction⟩ liftable

theorem profile_length_le_of_blocks {J : Type} [Fintype J] [DecidableEq J]
    (formula : I → Equation retained) (label : I → J)
    (project : J → (V ⧸ retained) →ₗ[F₂] (V ⧸ retained))
    (extracts : ∀ d i, project d (rowInQuotient retained formula i) =
      if label i = d then rowInQuotient retained formula i else 0) :
    (profile retained formula).length ≤
      ∑ d : J, 2 ^ ((univ : Finset I).filter fun i => label i = d).card := by
  classical
  let circuits := univ.powerset.filter (Circuit (rowInQuotient retained formula))
  let block (d : J) := (univ : Finset I).filter fun i => label i = d
  have inside : circuits ⊆ (univ : Finset J).biUnion (fun d => (block d).powerset) := by
    intro s present
    obtain ⟨d, contained⟩ := circuit_confined _ label project extracts s (mem_filter.mp present).2
    refine mem_biUnion.mpr ⟨d, mem_univ _, mem_powerset.mpr ?_⟩
    exact fun i used => mem_filter.mpr ⟨mem_univ _, contained i used⟩
  unfold profile
  rw [List.length_map, List.length_attach, Finset.length_toList]
  calc
    circuits.card ≤ ((univ : Finset J).biUnion fun d => (block d).powerset).card :=
      card_le_card inside
    _ ≤ ∑ d : J, (block d).powerset.card := card_biUnion_le
    _ = _ := by simp [block, card_powerset]

theorem profile_clause_width [FiniteDimensional F₂ V] (formula : I → Equation retained)
    (clause : Clause retained) (belongs : clause ∈ profile retained formula) :
    clause.length ≤ finrank F₂ (V ⧸ retained) + 2 := by
  classical
  obtain ⟨part, _, rfl⟩ := List.mem_map.mp belongs
  have circuit := (mem_filter.mp (Finset.mem_toList.mp part.property)).2
  have bound := circuit_card_le_rank_succ _ part.val circuit
  have guards := List.length_filterMap_le
    (fun i => (formula i).guard.map fun (row, value) => (row, 1 - value)) part.val.toList
  rw [Finset.length_toList] at guards
  change _ + 1 ≤ _
  omega

end Finite
end Guarded
end AffineCircuitProfile

#print axioms AffineCircuitProfile.solves_iff_zero_sums
#print axioms AffineCircuitProfile.bad_sum_contains_circuit
#print axioms AffineCircuitProfile.solves_iff_basis_checks
#print axioms AffineCircuitProfile.quotient_exact
#print axioms AffineCircuitProfile.profile_exact
#print axioms AffineCircuitProfile.profile_length_le_of_blocks
#print axioms AffineCircuitProfile.profile_clause_width
