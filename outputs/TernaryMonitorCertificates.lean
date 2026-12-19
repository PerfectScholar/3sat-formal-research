import TernarySelectorProbeHardness
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Transfer bounds for bounded-degree certificates on the Boolean cube. -/

namespace TernaryMonitorCertificates

noncomputable section

open AffinePivotDefect (F₂)
open AffineHullBlindCNF (Source sourceCNF decode)
open BooleanWitnessCircuitCNF (asBit)
open Cslib.Logic.PL MvPolynomial
open TernarySelectorProbeHardness (Variable Row clause)
open scoped BigOperators

abbrev Poly (V : Type) := MvPolynomial V F₂

variable {V : Type} {m : Nat}

/-- The polynomial takes value one exactly when the literal is false. -/
def falseFactor (lit : Literal V) : Poly V :=
  if lit.2 then 1 - X lit.1 else X lit.1

private theorem false_degree (lit : Literal V) : (falseFactor lit).totalDegree ≤ 1 := by
  unfold falseFactor
  split
  · exact (totalDegree_sub _ _).trans (by simp)
  · simp

private theorem false_value (lit : Literal V) (x : V → F₂) :
    eval x (falseFactor lit) = asBit (!(lit.eval (decode x))) := by
  obtain ⟨v, sign⟩ := lit
  cases sign <;> rcases AffinePivotDefect.bit_cases (x v) with h | h <;>
    simp [falseFactor, Literal.eval, decode, asBit, h]

private def tripleProduct (row : Fin 3 → Literal V) : Poly V :=
  falseFactor (row 0) * falseFactor (row 1) * falseFactor (row 2)

def sourceRow (f : Source V m) (c : Fin m) : Poly V := tripleProduct (f c)

def warmRow (f : Source V m) (r : Row m) : Poly (Variable V m) :=
  tripleProduct (clause f r)

private theorem triple_degree (row : Fin 3 → Literal V) : (tripleProduct row).totalDegree ≤ 3 :=
  (totalDegree_mul _ _).trans <| Nat.add_le_add
    ((totalDegree_mul _ _).trans (Nat.add_le_add (false_degree _) (false_degree _))) (false_degree _)

theorem warm_row_degree (f : Source V m) (r : Row m) : (warmRow f r).totalDegree ≤ 3 :=
  triple_degree _

abbrev aVar : Variable V m := .inr (.inl 0)
abbrev bVar : Variable V m := .inr (.inl 1)
abbrev tVar (c : Fin m) : Variable V m := .inr (.inr (c, 0))
abbrev uVar (c : Fin m) : Variable V m := .inr (.inr (c, 1))

def monitorProduct : Poly (Variable V m) := X aVar * X bVar

/-- The budget bounds the degree of every clause multiplier, before Boolean reduction.
The identity is required on the entire Boolean cube. -/
structure Certificate {A J : Type} [Fintype J] (rows : J → Poly A) (target : Poly A)
    (budget : Nat) where
  weight : J → Poly A
  degree : ∀ j, (weight j).totalDegree ≤ budget
  identity : ∀ x : A → F₂, eval x target = ∑ j, eval x (weight j) * eval x (rows j)

theorem Certificate.sound {A J : Type} [Fintype J] {rows : J → Poly A} {p : Poly A} {d : Nat}
    (proof : Certificate rows p d) (x : A → F₂) (satisfies : ∀ j, eval x (rows j) = 0) :
    eval x p = 0 := by
  rw [proof.identity x]
  simp [satisfies]

theorem source_row_zero (f : Source V m) (x : V → F₂) (c : Fin m) :
    eval x (sourceRow f c) = 0 ↔ ∃ i, Literal.eval (decode x) (f c i) = true := by
  have slots (p : Fin 3 → Prop) : (∃ i, p i) ↔ p 0 ∨ p 1 ∨ p 2 := by
    constructor
    · rintro ⟨i, holds⟩
      fin_cases i
      · exact Or.inl holds
      · exact Or.inr (Or.inl holds)
      · exact Or.inr (Or.inr holds)
    · rintro (h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  rw [slots]
  simp [sourceRow, tripleProduct, false_value, mul_eq_zero, or_assoc,
    BooleanWitnessCircuitCNF.asBit_eq_zero]

theorem refutation_sound (f : Source V m) {d : Nat}
    (proof : Certificate (sourceRow f) 1 d) :
    ¬ ∃ x : V → Bool, (sourceCNF f).eval x = true := by
  rintro ⟨x, model⟩
  let bits : V → F₂ := fun v => asBit (x v)
  have decoded : decode bits = x := by
    funext v
    cases hx : x v <;> simp [bits, decode, asBit, hx]
  have zeros (c : Fin m) : eval bits (sourceRow f c) = 0 := by
    apply (source_row_zero f bits c).mpr
    rw [decoded]
    exact (WideSelectorReduction.source_eval f _).mp model c
  have h := proof.sound bits zeros
  simp at h

def liftPoly (p : Poly V) : Poly (Variable V m) := rename Sum.inl p

def gateFalse (f : Source V m) (c : Fin m) (i : Fin 3) : Poly (Variable V m) :=
  liftPoly (falseFactor (f c i))

theorem gateFalse_degree (f : Source V m) (c : Fin m) (i : Fin 3) :
    (gateFalse f c i).totalDegree ≤ 1 :=
  (totalDegree_rename_le Sum.inl _).trans (false_degree _)

theorem lift_source_row (f : Source V m) (c : Fin m) :
    liftPoly (m := m) (sourceRow f c) = gateFalse f c 0 * gateFalse f c 1 * gateFalse f c 2 := by
  simp [liftPoly, sourceRow, tripleProduct, gateFalse]

private theorem falseFactor_lift (lit : Literal V) :
    falseFactor ((Sum.inl lit.1 : Variable V m), lit.2) = liftPoly (m := m) (falseFactor lit) := by
  obtain ⟨v, sign⟩ := lit
  cases sign <;> simp [falseFactor, liftPoly]

theorem gate0 (f : Source V m) (c : Fin m) :
    warmRow f (.inr (c, 0)) = monitorProduct * (1 - X (tVar c)) := rfl

private theorem header0 (f : Source V m) :
    warmRow f (.inl 0) = (1 - X aVar) * (1 - X bVar) * (1 - X (.inr (.inl 2))) := rfl

private theorem header1 (f : Source V m) :
    warmRow f (.inl 1) = X aVar * X (.inr (.inl 2)) * (1 - X bVar) := rfl

theorem gate1 (f : Source V m) (c : Fin m) :
    warmRow f (.inr (c, 1)) = X (tVar c) * gateFalse f c 0 * (1 - X (uVar c)) := by
  have a : clause f (.inr (c, 1)) 0 = (tVar c, false) := rfl
  have b : clause f (.inr (c, 1)) 1 = (.inl (f c 0).1, (f c 0).2) := rfl
  have h : clause f (.inr (c, 1)) 2 = (uVar c, true) := rfl
  rw [warmRow, tripleProduct, a, b, h, falseFactor_lift]
  rfl

theorem gate2 (f : Source V m) (c : Fin m) :
    warmRow f (.inr (c, 2)) = X (uVar c) * gateFalse f c 1 * gateFalse f c 2 := by
  have a : clause f (.inr (c, 2)) 0 = (uVar c, false) := rfl
  have b : clause f (.inr (c, 2)) 1 = (.inl (f c 1).1, (f c 1).2) := rfl
  have h : clause f (.inr (c, 2)) 2 = (.inl (f c 2).1, (f c 2).2) := rfl
  rw [warmRow, tripleProduct, a, b, h, falseFactor_lift, falseFactor_lift]
  rfl

private theorem sum_rows {R : Type} [AddCommMonoid R] (g : Row m → R) :
    (∑ r, g r) = (∑ i : Fin 2, g (.inl i)) +
      ∑ c : Fin m, (g (.inr (c, 0)) + g (.inr (c, 1)) + g (.inr (c, 2))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, add_assoc]

def activation (f : Source V m) : Variable V m → Poly V
  | .inl v => X v
  | .inr (.inl i) => if i = 2 then 0 else 1
  | .inr (.inr (c, i)) => if i = 0 then 1 else falseFactor (f c 0)

theorem activation_degree (f : Source V m) (v : Variable V m) :
    (activation f v).totalDegree ≤ 1 := by
  rcases v with v | (i | ⟨c, i⟩)
  · simp [activation]
  · change (if i = 2 then (0 : Poly V) else 1).totalDegree ≤ 1
    split <;> simp
  · change (if i = 0 then (1 : Poly V) else falseFactor (f c 0)).totalDegree ≤ 1
    split
    · simp
    · exact false_degree _

theorem substitution_degree {A B : Type} (sub : A → Poly B)
    (linear : ∀ a, (sub a).totalDegree ≤ 1) (p : Poly A) :
    (bind₁ sub p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  refine (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_).trans (le_totalDegree hd)
  simpa using Nat.mul_le_mul_left (d i) (linear i)

def activePoint (f : Source V m) (x : V → F₂) (v : Variable V m) : F₂ :=
  eval x (activation f v)

theorem eval_substitution {A B : Type} (x : B → F₂) (sub : A → Poly B) (p : Poly A) :
    eval x (bind₁ sub p) = eval (fun v => eval x (sub v)) p :=
  aeval_bind₁ x sub p

private theorem lift_value (f : Source V m) (x : V → F₂) (p : Poly V) :
    eval (activePoint f x) (liftPoly (m := m) p) = eval x p := by
  rw [liftPoly, eval_rename]
  have same : activePoint f x ∘ Sum.inl = x := by
    funext v
    simp [activePoint, activation, Function.comp_apply]
  rw [same]

private theorem active_monitor (f : Source V m) (x : V → F₂) :
    eval (activePoint f x) (monitorProduct (V := V) (m := m)) = 1 := by
  simp [monitorProduct, activePoint, activation]

theorem active_header (f : Source V m) (x : V → F₂) (i : Fin 2) :
    eval (activePoint f x) (warmRow f (.inl i)) = 0 := by
  fin_cases i
  · change eval (activePoint f x) (warmRow f (.inl 0)) = 0
    simp [header0, activePoint, activation]
  · change eval (activePoint f x) (warmRow f (.inl 1)) = 0
    simp [header1, activePoint, activation]

theorem active_gate0 (f : Source V m) (x : V → F₂) (c : Fin m) :
    eval (activePoint f x) (warmRow f (.inr (c, 0))) = 0 := by
  simp [gate0, monitorProduct, activePoint, activation]

theorem active_gate1 (f : Source V m) (x : V → F₂) (c : Fin m) :
    eval (activePoint f x) (warmRow f (.inr (c, 1))) = 0 := by
  rw [gate1]
  simp only [map_mul, map_sub, map_one, eval_X, gateFalse, lift_value, activePoint, activation,
    ite_true, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  rcases AffinePivotDefect.bit_cases (eval x (falseFactor (f c 0))) with h | h <;> simp [h]

private theorem active_gate2 (f : Source V m) (x : V → F₂) (c : Fin m) :
    eval (activePoint f x) (warmRow f (.inr (c, 2))) = eval x (sourceRow f c) := by
  rw [gate2]
  simp [sourceRow, tripleProduct, gateFalse, lift_value, activePoint, activation]

def specialize (f : Source V m) {d : Nat}
    (proof : Certificate (warmRow f) monitorProduct d) : Certificate (sourceRow f) 1 d where
  weight c := bind₁ (activation f) (proof.weight (.inr (c, 2)))
  degree c :=
    (substitution_degree _ (activation_degree f) _).trans (proof.degree _)
  identity x := by
    have h := proof.identity (activePoint f x)
    rw [sum_rows, active_monitor] at h
    simp only [active_header, active_gate0, active_gate1, active_gate2, mul_zero, Finset.sum_const_zero,
      zero_add, map_one] at h ⊢
    simp only [eval_substitution]
    exact h

private def multiplier (f : Source V m) (c : Fin m) (i : Fin 3) : Poly (Variable V m) :=
  if i = 0 then gateFalse f c 0 * gateFalse f c 1 * gateFalse f c 2 * (1 - X (uVar c))
  else if i = 1 then monitorProduct * gateFalse f c 1 * gateFalse f c 2
  else monitorProduct * gateFalse f c 0

private theorem multiplier_degree (f : Source V m) (c : Fin m) (i : Fin 3) :
    (multiplier f c i).totalDegree ≤ 4 := by
  have monitorBound : (monitorProduct (V := V) (m := m)).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by simp)
  have uBound : (1 - X (uVar (V := V) c) : Poly (Variable V m)).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  have g (i : Fin 3) := gateFalse_degree f c i
  have tripleBound : (gateFalse f c 0 * gateFalse f c 1 * gateFalse f c 2).totalDegree ≤ 3 :=
    (totalDegree_mul _ _).trans <| Nat.add_le_add
      ((totalDegree_mul _ _).trans (Nat.add_le_add (g 0) (g 1))) (g 2)
  unfold multiplier
  split
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add tripleBound uBound)
  · split
    · exact (totalDegree_mul _ _).trans <| Nat.add_le_add
        ((totalDegree_mul _ _).trans (Nat.add_le_add monitorBound (g 1))) (g 2)
    · exact (totalDegree_mul _ _).trans (by have := g 0; omega)

theorem gate_identity (f : Source V m) (c : Fin m) :
    monitorProduct * liftPoly (sourceRow f c) =
      ∑ i : Fin 3, multiplier f c i * warmRow f (.inr (c, i)) := by
  rw [Fin.sum_univ_three, gate0, gate1, gate2]
  have form : liftPoly (m := m) (sourceRow f c) =
      gateFalse f c 0 * gateFalse f c 1 * gateFalse f c 2 := by
    simp [liftPoly, sourceRow, tripleProduct, gateFalse]
  rw [form]
  simp [multiplier]
  ring

private def raisedWeight (f : Source V m) {d : Nat} (proof : Certificate (sourceRow f) 1 d) :
    Row m → Poly (Variable V m)
  | .inl _ => 0
  | .inr (c, i) => liftPoly (proof.weight c) * multiplier f c i

def liftRefutation (f : Source V m) {d : Nat} (proof : Certificate (sourceRow f) 1 d) :
    Certificate (warmRow f) monitorProduct (d + 4) where
  weight := raisedWeight f proof
  degree := by
    rintro (i | ⟨c, i⟩)
    · simp [raisedWeight]
    · exact (totalDegree_mul _ _).trans <| Nat.add_le_add
        ((totalDegree_rename_le Sum.inl _).trans (proof.degree c)) (multiplier_degree f c i)
  identity x := by
    have localGate (c : Fin m) :
        eval x monitorProduct * eval (x ∘ Sum.inl) (sourceRow f c) =
          ∑ i : Fin 3, eval x (multiplier f c i) * eval x (warmRow f (.inr (c, i))) := by
      have h := congrArg (eval x) (gate_identity f c)
      simpa only [map_mul, map_sum, liftPoly, eval_rename] using h
    have row (c : Fin m) :
        eval x monitorProduct * (eval (x ∘ Sum.inl) (proof.weight c) * eval (x ∘ Sum.inl) (sourceRow f c)) =
          ∑ i : Fin 3, eval x (raisedWeight f proof (.inr (c, i))) * eval x (warmRow f (.inr (c, i))) := by
      rw [mul_left_comm, localGate, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [raisedWeight, liftPoly, eval_rename, mul_assoc]
    have h := proof.identity (x ∘ Sum.inl)
    rw [map_one] at h
    calc
      _ = eval x monitorProduct * (∑ c : Fin m, eval (x ∘ Sum.inl) (proof.weight c) *
          eval (x ∘ Sum.inl) (sourceRow f c)) := by rw [← h, mul_one]
      _ = _ := by
        rw [Finset.mul_sum, sum_rows]
        simp only [raisedWeight, map_zero, zero_mul, Finset.sum_const_zero, zero_add]
        apply Finset.sum_congr rfl
        intro c _
        simpa [Fin.sum_univ_three, add_assoc, raisedWeight] using row c

theorem degree_transfer (f : Source V m) (d : Nat) :
    (Nonempty (Certificate (warmRow f) monitorProduct d) →
      Nonempty (Certificate (sourceRow f) 1 d)) ∧
    (Nonempty (Certificate (sourceRow f) 1 d) →
      Nonempty (Certificate (warmRow f) monitorProduct (d + 4))) :=
  ⟨fun ⟨p⟩ => ⟨specialize f p⟩, fun ⟨p⟩ => ⟨liftRefutation f p⟩⟩

theorem certificate_forces_warm_stop [Fintype V] [DecidableEq V] (f : Source V m) (labels : List V)
    (complete : ∀ v, v ∈ labels) {d : Nat} (proof : Certificate (warmRow f) monitorProduct d) :
    TernarySelectorWitnesses.hull (TernarySelectorProbeHardness.literals f)
      (TernarySelectorProbeHardness.SeedSet f labels) =
      affineSpan F₂ (TernarySelectorHull.lifted (TernarySelectorProbeHardness.literals f)) :=
  (TernarySelectorProbeHardness.warm_stop_iff f labels complete).mpr (refutation_sound f (specialize f proof))

theorem cube_sum_zero_of_small_degree {A : Type} [Fintype A] [DecidableEq A] (p : Poly A)
    (small : p.totalDegree < Fintype.card A) : (∑ x : A → F₂, eval x p) = 0 := by
  classical
  have monomialSum (s : A →₀ Nat) (hs : s ∈ p.support) :
      (∑ x : A → F₂, eval x (monomial s (p.coeff s))) = 0 := by
    have missing : ∃ i, s i = 0 := by
      by_contra! every
      have ordered : Fintype.card A ≤ ∑ i, s i := by
        simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset A)) fun i _ =>
          Nat.one_le_iff_ne_zero.mpr (every i))
      have bound : (∑ i, s i) ≤ p.totalDegree := by
        rw [← Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)]
        exact le_totalDegree hs
      exact (not_le_of_gt small) (ordered.trans bound)
    obtain ⟨i, absent⟩ := missing
    have form (x : A → F₂) : eval x (monomial s (p.coeff s)) =
        p.coeff s * ∏ j, x j ^ s j := by
      rw [eval_monomial, Finsupp.prod_fintype]
      intro j
      simp
    simp_rw [form]
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (j : A) (b : F₂) => b ^ s j)]
    have zero : (∑ b : F₂, b ^ s i) = 0 := by rw [absent]; decide
    rw [Finset.prod_eq_zero (Finset.mem_univ i) zero, mul_zero]
  calc
    _ = ∑ x : A → F₂, ∑ s ∈ p.support, eval x (monomial s (p.coeff s)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← map_sum, ← p.as_sum]
    _ = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun s hs => monomialSum s hs

def sampleSource : Source (Fin 3) 1 := fun _ i => (i, false)

def sampleTarget : Poly (Variable (Fin 3) 1) :=
  monitorProduct * liftPoly (sourceRow sampleSource 0)

private def face : Variable (Fin 3) 1 → Poly (Fin 4)
  | .inl i => if i = 0 then 1 else if i = 1 then X 2 else X 3
  | .inr (.inl i) => if i = 0 then X 0 else if i = 1 then X 1 else 1 - X 0 - X 1
  | .inr (.inr (_, i)) => if i = 0 then 1 else 0

private theorem face_degree (v : Variable (Fin 3) 1) : (face v).totalDegree ≤ 1 := by
  rcases v with i | (i | ⟨c, i⟩)
  · fin_cases i <;> simp [face]
  · have first : (1 - X (0 : Fin 4) : Poly (Fin 4)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp)
    have last : (1 - X (0 : Fin 4) - X 1 : Poly (Fin 4)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le first (by simp))
    fin_cases i <;> simp [face, last]
  · fin_cases i <;> simp [face]

private def facePoint (x : Fin 4 → F₂) (i : Variable (Fin 3) 1) : F₂ := eval x (face i)

private theorem sample_gate_false (x : Fin 4 → F₂) (i : Fin 3) :
    eval (facePoint x) (gateFalse sampleSource 0 i) = facePoint x (.inl i) := by
  simp [gateFalse, liftPoly, falseFactor, sampleSource]

private theorem sample_face_rows (x : Fin 4 → F₂) (r : Row 1) :
    eval (facePoint x) (warmRow sampleSource r) = if r = .inr (0, 1) then 1 else 0 := by
  rcases r with i | ⟨c, i⟩
  · fin_cases i
    · change eval (facePoint x) (warmRow sampleSource (.inl 0)) = 0
      rw [header0]
      rcases AffinePivotDefect.bit_cases (x 0) with h | h <;>
      rcases AffinePivotDefect.bit_cases (x 1) with k | k <;> simp [facePoint, face, h, k]
    · change eval (facePoint x) (warmRow sampleSource (.inl 1)) = 0
      rw [header1]
      rcases AffinePivotDefect.bit_cases (x 0) with h | h <;>
      rcases AffinePivotDefect.bit_cases (x 1) with k | k <;> simp [facePoint, face, h, k]
  · fin_cases c
    fin_cases i
    · change eval (facePoint x) (warmRow sampleSource (.inr (0, 0))) = 0
      simp [gate0, monitorProduct, facePoint, face]
    · change eval (facePoint x) (warmRow sampleSource (.inr (0, 1))) = 1
      simp [gate1, sample_gate_false, facePoint, face]
    · change eval (facePoint x) (warmRow sampleSource (.inr (0, 2))) = 0
      simp [gate2, sample_gate_false, facePoint, face]

private theorem sample_face_target (x : Fin 4 → F₂) :
    eval (facePoint x) sampleTarget = x 0 * x 1 * x 2 * x 3 := by
  simp [sampleTarget, monitorProduct, liftPoly, sourceRow, tripleProduct,
    sampleSource, falseFactor, facePoint, face, mul_assoc]

theorem local_multiplier_at_least_four {d : Nat}
    (proof : Certificate (warmRow sampleSource) sampleTarget d) : 4 ≤ d := by
  classical
  let p := bind₁ face (proof.weight (.inr (0, 1)))
  by_contra! small
  have hdegree : p.totalDegree < Fintype.card (Fin 4) := by
    have cap := (substitution_degree face face_degree _).trans (proof.degree (.inr (0, 1)))
    simpa [Fintype.card_fin] using cap.trans_lt small
  have eq (x : Fin 4 → F₂) : eval x p = x 0 * x 1 * x 2 * x 3 := by
    have v := proof.identity (facePoint x)
    rw [sample_face_target] at v
    simp only [sample_face_rows, mul_ite, mul_one, mul_zero] at v
    rw [Finset.sum_eq_single (.inr (0, 1))] at v
    · simp only [p, eval_substitution]
      exact v.symm
    · intro i _ different
      simp [different]
    · simp
  have even := cube_sum_zero_of_small_degree p hdegree
  simp_rw [eq] at even
  have odd : (∑ x : Fin 4 → F₂, x 0 * x 1 * x 2 * x 3) = 1 := by decide
  rw [odd] at even
  exact one_ne_zero even

theorem local_multiplier_four_suffices : Nonempty (Certificate (warmRow sampleSource) sampleTarget 4) := by
  let weight : Row 1 → Poly (Variable (Fin 3) 1)
    | .inl _ => 0
    | .inr (c, i) => multiplier sampleSource c i
  refine ⟨⟨weight, ?_, ?_⟩⟩
  · rintro (i | ⟨c, i⟩)
    · simp [weight]
    · exact multiplier_degree sampleSource c i
  · intro x
    rw [sum_rows]
    have h := congrArg (eval x) (gate_identity sampleSource 0)
    simpa [sampleTarget, weight, Fin.sum_univ_three, add_assoc] using h

private def indicator {A : Type} [Fintype A] (a : A → F₂) : Poly A :=
  ∏ v, if a v = 1 then X v else 1 - X v

private theorem indicator_degree {A : Type} [Fintype A] (a : A → F₂) :
    (indicator a).totalDegree ≤ Fintype.card A := by
  unfold indicator
  apply (totalDegree_finsetProd _ _).trans
  have bound (v : A) : (if a v = 1 then X v else 1 - X v : Poly A).totalDegree ≤ 1 := by
    split
    · simp
    · exact (totalDegree_sub _ _).trans (by simp)
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset A)) fun v _ => bound v)

private theorem indicator_value {A : Type} [Fintype A] (x a : A → F₂) :
    eval x (indicator a) = if x = a then 1 else 0 := by
  classical
  unfold indicator
  rw [map_prod]
  by_cases same : x = a
  · subst x
    simp only [ite_true]
    apply Finset.prod_eq_one
    intro v _
    rcases AffinePivotDefect.bit_cases (a v) with h | h <;> simp [h]
  · rw [ite_eq_right same]
    obtain ⟨v, differs⟩ : ∃ v, x v ≠ a v := by
      by_contra! equal
      exact same (funext equal)
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    rcases AffinePivotDefect.bit_cases (a v) with a0 | a1 <;>
      rcases AffinePivotDefect.bit_cases (x v) with x0 | x1 <;>
      simp_all

theorem refutation_at_most_n [Fintype V] [DecidableEq V] (f : Source V m)
    (unsat : ¬ ∃ x : V → Bool, (sourceCNF f).eval x = true) :
    Nonempty (Certificate (sourceRow f) 1 (Fintype.card V)) := by
  classical
  have each (x : V → F₂) : ∃ c, eval x (sourceRow f c) = 1 := by
    by_contra! none
    apply unsat
    refine ⟨decode x, (WideSelectorReduction.source_eval f _).mpr ?_⟩
    intro c
    apply (source_row_zero f x c).mp
    rcases AffinePivotDefect.bit_cases (eval x (sourceRow f c)) with h | h
    · exact h
    · exact (none c h).elim
  choose bad violated using each
  let w (c : Fin m) : Poly V := ∑ x : V → F₂, if bad x = c then indicator x else 0
  refine ⟨⟨w, ?_, ?_⟩⟩
  · intro c
    apply totalDegree_finsetSum_le
    intro x _
    by_cases select : bad x = c
    · simpa [select] using indicator_degree x
    · simp [select]
  · intro x
    have value (c : Fin m) : eval x (w c) = if bad x = c then 1 else 0 := by
      change eval x (∑ y : V → F₂, if bad y = c then indicator y else 0) = _
      rw [map_sum, Finset.sum_eq_single x]
      · by_cases select : bad x = c <;> simp [select, indicator_value]
      · intro y _ different
        by_cases select : bad y = c <;> simp [select, indicator_value, Ne.symm different]
      · simp
    simp only [map_one, value]
    rw [Finset.sum_eq_single (bad x)]
    · simp [violated x]
    · intro c _ other
      simp [Ne.symm other]
    · simp

theorem monitor_certificate_iff_unsat [Fintype V] [DecidableEq V] (f : Source V m) :
    Nonempty (Certificate (warmRow f) monitorProduct (Fintype.card V + 4)) ↔
      ¬ ∃ x : V → Bool, (sourceCNF f).eval x = true := by
  constructor
  · rintro ⟨p⟩
    exact refutation_sound f (specialize f p)
  · intro unsat
    obtain ⟨p⟩ := refutation_at_most_n f unsat
    exact ⟨liftRefutation f p⟩

end

end TernaryMonitorCertificates

#print axioms TernaryMonitorCertificates.refutation_sound
#print axioms TernaryMonitorCertificates.gate_identity
#print axioms TernaryMonitorCertificates.degree_transfer
#print axioms TernaryMonitorCertificates.local_multiplier_at_least_four
#print axioms TernaryMonitorCertificates.local_multiplier_four_suffices
#print axioms TernaryMonitorCertificates.monitor_certificate_iff_unsat
