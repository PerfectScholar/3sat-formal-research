import AffinePivotDefect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Synthesize one affine witness on a specified affine domain. Each
nonempty activation slice gives one anchor and a basis of directions,
all as linear equations on the same witness parameters. -/

namespace AffineWitnessRegion

open AffinePivotDefect Module

variable {B H : Type} [AddCommGroup B] [Module F₂ B] [AddCommGroup H] [Module F₂ H]

structure Equation (B H : Type) [AddCommGroup B] [Module F₂ B] [AddCommGroup H] [Module F₂ H] where
  guard : Option (Dual F₂ B × F₂)
  visible : Dual F₂ B
  hidden : Dual F₂ H
  target : F₂

def Equation.Active (eq : Equation B H) (x : B) : Prop :=
  match eq.guard with
  | none => True
  | some (observe, bit) => observe x = bit

def Equation.Holds (eq : Equation B H) (x : B) (y : H) : Prop :=
  eq.Active x → eq.visible x + eq.hidden y = eq.target

abbrev Parameter (D : Submodule F₂ B) (H : Type) [AddCommGroup H] [Module F₂ H] :=
  H × (D →ₗ[F₂] H)

def witness {D : Submodule F₂ B} (params : Parameter D H) (d : D) : H :=
  params.1 + params.2 d

def Valid {D : Submodule F₂ B} (center : B) (system : List (Equation B H))
    (params : Parameter D H) : Prop :=
  ∀ d : D, ∀ eq ∈ system, eq.Holds (center + d.val) (witness params d)

def directions (D : Submodule F₂ B) (eq : Equation B H) : Submodule F₂ D :=
  match eq.guard with
  | none => ⊤
  | some (observe, _) => LinearMap.ker (observe.comp D.subtype)

theorem active_iff_mem_directions {D : Submodule F₂ B} (eq : Equation B H)
    (center : B) (anchor : D) (active : eq.Active (center + anchor.val)) (d : D) :
    eq.Active (center + d.val) ↔ d - anchor ∈ directions D eq := by
  cases guardEq : eq.guard with
  | none => simp [directions, Equation.Active, guardEq]
  | some pair =>
    obtain ⟨observe, bit⟩ := pair
    have anchorValue : observe (center + anchor.val) = bit := by
      simpa [Equation.Active, guardEq] using active
    simp only [Equation.Active, directions, guardEq, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.subtype_apply, map_sub, sub_eq_zero]
    rw [← anchorValue, map_add, map_add, add_right_inj]

abbrev ParameterEquation (P : Type) [AddCommGroup P] [Module F₂ P] :=
  Dual F₂ P × F₂

def Satisfies {P : Type} [AddCommGroup P] [Module F₂ P]
    (system : List (ParameterEquation P)) (p : P) : Prop :=
  ∀ eq ∈ system, eq.1 p = eq.2

private def atVector {D : Submodule F₂ B} (d : D) : Parameter D H →ₗ[F₂] H :=
  (LinearMap.applyₗ d).comp (LinearMap.snd F₂ H (D →ₗ[F₂] H))

def anchorCheck {D : Submodule F₂ B} (eq : Equation B H) (center : B) (d : D) :
    ParameterEquation (Parameter D H) :=
  (eq.hidden.comp (LinearMap.fst F₂ H (D →ₗ[F₂] H) + atVector d),
    eq.target - eq.visible (center + d.val))

def directionCheck {D : Submodule F₂ B} (eq : Equation B H) (d : D) :
    ParameterEquation (Parameter D H) :=
  (eq.hidden.comp (atVector d), -eq.visible d.val)

private theorem anchorCheck_exact {D : Submodule F₂ B} (eq : Equation B H) (center : B)
    (anchor : D) (params : Parameter D H) :
    (anchorCheck eq center anchor).1 params = (anchorCheck eq center anchor).2 ↔
      eq.visible (center + anchor.val) + eq.hidden (witness params anchor) = eq.target := by
  change eq.hidden (params.1 + params.2 anchor) =
    eq.target - eq.visible (center + anchor.val) ↔ _
  rw [eq_sub_iff_add_eq, add_comm]
  rfl

private theorem directionCheck_exact {D : Submodule F₂ B} (eq : Equation B H)
    (v : D) (params : Parameter D H) :
    (directionCheck eq v).1 params = (directionCheck eq v).2 ↔
      (eq.visible.comp D.subtype + eq.hidden.comp params.2) v = 0 := by
  change eq.hidden (params.2 v) = - eq.visible v.val ↔
    eq.visible v.val + eq.hidden (params.2 v) = 0
  constructor
  · intro h
    rw [h, add_neg_cancel]
  · intro h
    calc
      eq.hidden (params.2 v) =
          -eq.visible v.val + (eq.visible v.val + eq.hidden (params.2 v)) := by abel
      _ = -eq.visible v.val := by rw [h, add_zero]

private theorem anchored_slice_exact {D : Submodule F₂ B} (eq : Equation B H)
    (center : B) (anchor : D) (active : eq.Active (center + anchor.val))
    (params : Parameter D H) :
    (∀ d : D, eq.Holds (center + d.val) (witness params d)) ↔
      (anchorCheck eq center anchor).1 params = (anchorCheck eq center anchor).2 ∧
        ∀ v : directions D eq, (directionCheck eq v.val).1 params = (directionCheck eq v.val).2 := by
  let linear : D →ₗ[F₂] F₂ := eq.visible.comp D.subtype + eq.hidden.comp params.2
  have eval (d : D) : eq.visible (center + d.val) + eq.hidden (witness params d) =
      (eq.visible center + eq.hidden params.1) + linear d := by
    change eq.visible (center + d.val) + eq.hidden (params.1 + params.2 d) =
      (eq.visible center + eq.hidden params.1) + (eq.visible d.val + eq.hidden (params.2 d))
    rw [map_add, map_add]
    abel
  rw [anchorCheck_exact]
  constructor
  · intro all
    refine ⟨all anchor active, fun v => (directionCheck_exact eq v.val params).mpr ?_⟩
    have atAnchor := all anchor active
    let b := anchor + v.val
    have atB : eq.Active (center + b.val) := by
      apply (active_iff_mem_directions eq center anchor active b).mpr
      have h : b - anchor = v.val := by simp [b]
      rw [h]
      exact v.property
    have equal := (all b atB).trans atAnchor.symm
    rw [eval, eval] at equal
    have same := add_left_cancel equal
    change linear (anchor + v.val) = linear anchor at same
    rw [map_add] at same
    exact add_left_cancel (same.trans (add_zero _).symm)
  · rintro ⟨atAnchor, allDirections⟩ d activated
    have member := (active_iff_mem_directions eq center anchor active d).mp activated
    have kills : linear (d - anchor) = 0 :=
      (directionCheck_exact eq (d - anchor) params).mp (allDirections ⟨d - anchor, member⟩)
    rw [map_sub, sub_eq_zero] at kills
    rw [eval, kills, ← eval]
    exact atAnchor

/-- If every guard is constant on a region, pointwise feasibility of the
    whole region guarantees a simultaneous affine witness. -/
theorem affine_of_constant_guards {D : Submodule F₂ B} (center : B)
    (system : List (Equation B H))
    (stable : ∀ eq ∈ system, ∀ d : D, eq.Active (center + d.val) ↔ eq.Active center) :
    (∀ d : D, ∃ y : H, ∀ eq ∈ system, eq.Holds (center + d.val) y) ↔
      ∃ params : Parameter D H, Valid center system params := by
  constructor
  · intro every
    obtain ⟨atCenter, feasibleAtCenter⟩ := every 0
    let Live := {i : Fin system.length // (system.get i).Active center}
    let hiddenMap : H →ₗ[F₂] (Live → F₂) :=
      LinearMap.pi fun i : Live => (system.get i.val).hidden
    let slopeTarget : D →ₗ[F₂] (Live → F₂) :=
      LinearMap.pi fun i : Live => -((system.get i.val).visible.comp D.subtype)
    have origin (i : Live) :
        (system.get i.val).visible center + (system.get i.val).hidden atCenter =
          (system.get i.val).target := by
      have base := feasibleAtCenter (system.get i.val) (List.get_mem _ _)
      change (system.get i.val).Active (center + (0 : D).val) → _ at base
      simpa using base (by simpa using i.property)
    have inRange (d : D) : slopeTarget d ∈ LinearMap.range hiddenMap := by
      obtain ⟨y, satisfied⟩ := every d
      refine ⟨y - atCenter, ?_⟩
      funext i
      let eq := system.get i.val
      have here := satisfied eq (List.get_mem _ _) ((stable eq (List.get_mem _ _) d).mpr i.property)
      change eq.visible (center + d.val) + eq.hidden y = eq.target at here
      have base := origin i
      change eq.visible center + eq.hidden atCenter = eq.target at base
      change eq.hidden (y - atCenter) = -eq.visible d.val
      rw [map_sub]
      rw [map_add] at here
      calc
        _ = (eq.visible center + eq.visible d.val + eq.hidden y) -
            (eq.visible center + eq.hidden atCenter) - eq.visible d.val := by abel
        _ = _ := by rw [here, base, sub_self, zero_sub]
    let toRange := slopeTarget.codRestrict (LinearMap.range hiddenMap) inRange
    obtain ⟨lift, liftExact⟩ :=
      hiddenMap.rangeRestrict.exists_rightInverse_of_surjective hiddenMap.range_rangeRestrict
    let slope := lift.comp toRange
    refine ⟨(atCenter, slope), fun d eq present active => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp present
    let live : Live := ⟨i, (stable (system.get i) (List.get_mem _ _) d).mp active⟩
    have possible := congrArg Subtype.val (LinearMap.congr_fun liftExact (toRange d))
    change hiddenMap (slope d) = slopeTarget d at possible
    have delta := congrFun possible live
    change (system.get i).hidden (slope d) = -(system.get i).visible d.val at delta
    have base := origin live
    change (system.get i).visible (center + d.val) +
      (system.get i).hidden (atCenter + slope d) = (system.get i).target
    rw [map_add, map_add]
    calc
      _ = ((system.get i).visible center + (system.get i).hidden atCenter) +
          ((system.get i).visible d.val + (system.get i).hidden (slope d)) := by abel
      _ = _ := by rw [base, delta, add_neg_cancel, add_zero]
  · rintro ⟨params, valid⟩ d
    exact ⟨witness params d, valid d⟩

/-- Grouping inputs by a linear observation that determines all guards
    reduces pointwise feasibility to one affine witness per realizable tag. -/
theorem fibers_iff_affine_sections {S : Type} [AddCommGroup S] [Module F₂ S]
    (observe : B →ₗ[F₂] S) (system : List (Equation B H))
    (determines : ∀ eq ∈ system, ∀ x y, observe x = observe y → (eq.Active x ↔ eq.Active y))
    (representative : LinearMap.range observe → B)
    (realizes : ∀ tag, observe (representative tag) = tag.val) :
    (∀ x : B, ∃ y : H, ∀ eq ∈ system, eq.Holds x y) ↔
      ∀ tag, ∃ params : Parameter (LinearMap.ker observe) H,
        Valid (representative tag) system params := by
  constructor
  · intro every tag
    apply (affine_of_constant_guards (D := LinearMap.ker observe) (representative tag) system ?_).mp
    · exact fun d => every (representative tag + d.val)
    · intro eq present d
      apply determines eq present
      rw [map_add, LinearMap.mem_ker.mp d.property, add_zero]
  · intro sections x
    let tag : LinearMap.range observe := ⟨observe x, ⟨x, rfl⟩⟩
    let center := representative tag
    have inKernel : x - center ∈ LinearMap.ker observe := by
      apply LinearMap.mem_ker.mpr
      change observe (x - representative tag) = 0
      rw [map_sub, realizes, show tag.val = observe x from rfl, sub_self]
    let d : LinearMap.ker observe := ⟨x - center, inKernel⟩
    obtain ⟨params, solves⟩ := sections tag
    refine ⟨witness params d, ?_⟩
    have same : representative tag + d.val = x := by
      change center + (x - center) = x
      abel
    have h := solves d
    rw [same] at h
    exact h

section Compile

variable [FiniteDimensional F₂ B]

noncomputable def checksFor {D : Submodule F₂ B} (eq : Equation B H) (center : B) :
    List (ParameterEquation (Parameter D H)) := by
  classical
  exact if active : ∃ d : D, eq.Active (center + d.val) then
    anchorCheck eq center (Classical.choose active) ::
      List.ofFn (fun i => directionCheck eq
        ((Module.finBasis F₂ (directions D eq)) i).val)
  else []

theorem checksFor_exact {D : Submodule F₂ B} (eq : Equation B H) (center : B)
    (params : Parameter D H) :
    Satisfies (checksFor eq center) params ↔
      ∀ d : D, eq.Holds (center + d.val) (witness params d) := by
  classical
  unfold checksFor
  split
  · rename_i active
    let anchor := Classical.choose active
    let basis := Module.finBasis F₂ (directions D eq)
    rw [anchored_slice_exact eq center anchor (Classical.choose_spec active) params]
    have basisTest : Satisfies (List.ofFn fun i => directionCheck eq (basis i).val) params ↔
        ∀ v : directions D eq, (directionCheck eq v.val).1 params = (directionCheck eq v.val).2 := by
      constructor
      · intro checks
        let test := ((eq.visible.comp D.subtype + eq.hidden.comp params.2).comp
          (directions D eq).subtype)
        have vanishes : test = 0 := by
          apply basis.ext
          intro i
          exact (directionCheck_exact eq (basis i).val params).mp
            (checks _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
        intro v
        exact (directionCheck_exact eq v.val params).mpr (LinearMap.congr_fun vanishes v)
      · intro all line present
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp present
        exact all (basis i)
    change Satisfies (anchorCheck eq center anchor ::
      List.ofFn (fun i => directionCheck eq (basis i).val)) params ↔ _
    simp only [Satisfies, List.forall_mem_cons]
    exact and_congr_right (fun _ => basisTest)
  · rename_i absent
    constructor
    · intro _ d fires
      exact False.elim (absent ⟨d, fires⟩)
    · intro _
      simp [Satisfies]

theorem checksFor_length_le {D : Submodule F₂ B} (eq : Equation B H) (center : B) :
    (checksFor (D := D) eq center).length ≤ finrank F₂ D + 1 := by
  unfold checksFor
  split
  · simp only [List.length_cons, List.length_ofFn, add_le_add_iff_right]
    exact Submodule.finrank_le _
  · simp

noncomputable def compile {D : Submodule F₂ B} (center : B) (system : List (Equation B H)) :
    List (ParameterEquation (Parameter D H)) :=
  system.flatMap (fun eq => checksFor eq center)

/-- The compiled equations characterize all affine witness sections on the
    supplied domain, including the case of guards that never fire there. -/
theorem compile_exact {D : Submodule F₂ B} (center : B) (system : List (Equation B H))
    (params : Parameter D H) :
    Satisfies (compile center system) params ↔ Valid center system params := by
  constructor
  · intro solved d eq belongs
    have source : Satisfies (checksFor eq center) params :=
      fun line present => solved line (List.mem_flatMap.mpr ⟨eq, belongs, present⟩)
    exact (checksFor_exact eq center params).mp source d
  · intro valid line inCompiled
    obtain ⟨eq, belongs, present⟩ := List.mem_flatMap.mp inCompiled
    exact (checksFor_exact eq center params).mpr (fun d => valid d eq belongs) line present

theorem compile_length {D : Submodule F₂ B} (center : B) (system : List (Equation B H)) :
    (compile (D := D) center system).length ≤ system.length * (finrank F₂ D + 1) := by
  induction system with
  | nil => simp [compile]
  | cons eq rest ih =>
    simp only [compile, List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul] at ih ⊢
    rw [Nat.add_comm]
    exact Nat.add_le_add ih (checksFor_length_le eq center)

theorem parameter_finrank [FiniteDimensional F₂ H] (D : Submodule F₂ B) :
    finrank F₂ (Parameter D H) = (finrank F₂ D + 1) * finrank F₂ H := by
  rw [Module.finrank_prod, Module.finrank_linearMap, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem tag_count {S : Type} [AddCommGroup S] [Module F₂ S] (observe : B →ₗ[F₂] S)
    [Fintype (LinearMap.range observe)] :
    Fintype.card (LinearMap.range observe) = 2 ^ finrank F₂ (LinearMap.range observe) := by
  rw [Fintype.card_congr (Module.finBasis F₂ (LinearMap.range observe)).equivFun.toEquiv]
  simp [ZMod.card]

/-- With guard observation rank k, each tag has a parameter system for a
    domain of dimension dim(B)-k. -/
theorem compiled_fiber_length {S : Type} [AddCommGroup S] [Module F₂ S]
    (observe : B →ₗ[F₂] S) (center : B) (system : List (Equation B H)) :
    (compile (D := LinearMap.ker observe) center system).length ≤
      system.length * (finrank F₂ B - finrank F₂ (LinearMap.range observe) + 1) := by
  have rank := observe.finrank_range_add_finrank_ker
  rw [show finrank F₂ B - finrank F₂ (LinearMap.range observe) =
    finrank F₂ (LinearMap.ker observe) by omega]
  exact compile_length center system

theorem fibers_iff_compiled_systems {S : Type} [AddCommGroup S] [Module F₂ S]
    (observe : B →ₗ[F₂] S) (system : List (Equation B H))
    (determines : ∀ eq ∈ system, ∀ x y, observe x = observe y → (eq.Active x ↔ eq.Active y))
    (representative : LinearMap.range observe → B)
    (realizes : ∀ tag, observe (representative tag) = tag.val) :
    (∀ x : B, ∃ y : H, ∀ eq ∈ system, eq.Holds x y) ↔
      ∀ tag, ∃ params : Parameter (LinearMap.ker observe) H,
        Satisfies (compile (representative tag) system) params := by
  rw [fibers_iff_affine_sections observe system determines representative realizes]
  exact forall_congr' (fun tag => exists_congr (fun params =>
    (compile_exact (representative tag) system params).symm))

end Compile
end AffineWitnessRegion

#print axioms AffineWitnessRegion.active_iff_mem_directions
#print axioms AffineWitnessRegion.affine_of_constant_guards
#print axioms AffineWitnessRegion.fibers_iff_affine_sections
#print axioms AffineWitnessRegion.compile_exact
#print axioms AffineWitnessRegion.compile_length
#print axioms AffineWitnessRegion.parameter_finrank
#print axioms AffineWitnessRegion.tag_count
#print axioms AffineWitnessRegion.compiled_fiber_length
#print axioms AffineWitnessRegion.fibers_iff_compiled_systems
