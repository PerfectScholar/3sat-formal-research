import BooleanPolynomialCalculus
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Degree and line-count transfers for the ternary monitor reduction. -/

namespace TernaryMonitorCalculus

open AffinePivotDefect (F₂)
open AffineHullBlindCNF (Source)
open BooleanPolynomialCalculus MvPolynomial TernaryMonitorCertificates
open TernarySelectorProbeHardness (Variable Row)

noncomputable section

variable {V : Type} {m : Nat}

private inductive LinearFactor : Poly V → Prop
  | constZero : LinearFactor 0
  | constOne : LinearFactor 1
  | pos (v : V) : LinearFactor (X v)
  | neg (v : V) : LinearFactor (1 - X v)

private theorem prod_degree {A : Type} {p q : Poly A} {i j : Nat}
    (hp : p.totalDegree ≤ i) (hq : q.totalDegree ≤ j) :
    (p * q).totalDegree ≤ i + j :=
  (totalDegree_mul _ _).trans (Nat.add_le_add hp hq)

private theorem var_degree (v : V) : (X v : Poly V).totalDegree ≤ 1 := by simp

private theorem complement_degree (v : V) : (1 - X v : Poly V).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (by simp)

private theorem multiply_linear {axioms assumed : Set (Poly V)} {d k : Nat} {p f : Poly V}
    (prior : Block axioms d assumed k p) (bound : p.totalDegree + 1 ≤ d) (shape : LinearFactor f) :
    Block axioms d assumed (k + 2) (f * p) := by
  cases shape with
  | constZero =>
    rw [zero_mul]
    exact Block.zero.cost_mono (by omega)
  | constOne =>
    rw [one_mul]
    exact prior.cost_mono (by omega)
  | pos v =>
    have term : (X v * p).totalDegree ≤ d := (prod_degree (var_degree v) le_rfl).trans
      (Nat.add_comm 1 p.totalDegree ▸ bound)
    exact (prior.timesVar v term).cost_mono (by omega)
  | neg v =>
    have term : (X v * p).totalDegree ≤ d := (prod_degree (var_degree v) le_rfl).trans
      (Nat.add_comm 1 p.totalDegree ▸ bound)
    have represent : combination 1 (-1) p (X v * p) = (1 - X v) * p := by
      rw [combination, one_smul, neg_one_smul, sub_mul, one_mul, sub_eq_add_neg]
    rw [← represent]
    exact prior.next_with_both
      (fun _ pSeen => .timesVar v pSeen term)
      (fun _ pSeen qSeen => .linear 1 (-1) pSeen qSeen (combination_degree (by omega) term))

private theorem false_shape (lit : Cslib.Logic.PL.Literal V) : LinearFactor (falseFactor lit) := by
  rcases lit with ⟨v, p⟩
  cases p
  · exact .pos v
  · exact .neg v

private theorem gate_shape (f : Source V m) (c : Fin m) (i : Fin 3) :
    LinearFactor (gateFalse f c i) := by
  by_cases sign : (f c i).2 = true
  · simpa [gateFalse, liftPoly, falseFactor, sign] using
      (LinearFactor.neg (.inl (f c i).1 : Variable V m))
  · simpa [gateFalse, liftPoly, falseFactor, sign] using
      (LinearFactor.pos (.inl (f c i).1 : Variable V m))

private theorem activation_shape (f : Source V m) (v : Variable V m) :
    LinearFactor (activation f v) := by
  rcases v with v | (i | ⟨c, i⟩)
  · exact .pos v
  · change LinearFactor (if i = 2 then (0 : Poly V) else 1)
    split
    · exact .constZero
    · exact .constOne
  · change LinearFactor (if i = 0 then (1 : Poly V) else falseFactor (f c 0))
    split
    · exact .constOne
    · exact false_shape _

private theorem specialization_lift (f : Source V m) (p : Poly V) :
    bind₁ (activation f) (liftPoly (m := m) p) = p := by
  have identity : (bind₁ (activation f)).comp (rename (Sum.inl : V → Variable V m)) =
      AlgHom.id F₂ (Poly V) := by
    ext v
    simp [activation]
  exact DFunLike.congr_fun identity p

private theorem specialization_gate2 (f : Source V m) (c : Fin m) :
    bind₁ (activation f) (warmRow f (.inr (c, 2))) = sourceRow f c := by
  rw [gate2]
  simpa [gateFalse, activation, specialization_lift] using
    (show falseFactor (f c 0) * falseFactor (f c 1) * falseFactor (f c 2) = sourceRow f c from rfl)

private theorem specialization_input (f : Source V m) (r : Row m) {d : Nat}
    {assumed : Set (Poly V)} (bound : (warmRow f r).totalDegree ≤ d) :
    Block (Set.range (sourceRow f)) d assumed 2 (bind₁ (activation f) (warmRow f r)) := by
  have degree : (bind₁ (activation f) (warmRow f r)).totalDegree ≤ d :=
    (substitution_degree _ (activation_degree f) _).trans bound
  have fromZero (gone : ∀ x : V → F₂, eval (activePoint f x) (warmRow f r) = 0) :
      Block (Set.range (sourceRow f)) d assumed 2 (bind₁ (activation f) (warmRow f r)) :=
    Block.zero.normalize (fun x => by rw [eval_substitution, map_zero]; exact (gone x).symm) degree
  rcases r with i | ⟨c, i⟩
  · exact fromZero fun x => active_header f x i
  · fin_cases i
    · exact fromZero fun x => active_gate0 f x c
    · exact fromZero fun x => active_gate1 f x c
    · change Block _ _ _ _ (bind₁ (activation f) (warmRow f (.inr (c, 2))))
      have dg := degree
      change (bind₁ (activation f) (warmRow f (.inr (c, 2)))).totalDegree ≤ d at dg
      rw [specialization_gate2] at dg ⊢
      exact (Block.fromAxiom (Set.mem_range_self c) dg).cost_mono (by decide)

private theorem specialized_step (f : Source V m) {d : Nat} {known : List (Poly (Variable V m))}
    {p : Poly (Variable V m)} (priorDegree : ∀ q ∈ known, q.totalDegree ≤ d)
    (step : Rule (Set.range (warmRow f)) d known p) :
    Block (Set.range (sourceRow f)) d ((∅ : Set (Poly V)) ∪ bind₁ (activation f) '' {q | q ∈ known})
      2 (bind₁ (activation f) p) := by
  classical
  let map := bind₁ (activation f)
  have mapped {q : Poly (Variable V m)} (h : q ∈ known) :
      Block (Set.range (sourceRow f)) d ((∅ : Set (Poly V)) ∪ map '' {q | q ∈ known}) 0 (map q) :=
    Block.known (Or.inr ⟨q, h, rfl⟩)
  have degree {q : Poly (Variable V m)} (h : q.totalDegree ≤ d) : (map q).totalDegree ≤ d :=
    (substitution_degree _ (activation_degree f) _).trans h
  change Block _ _ _ 2 (map p)
  cases step with
  | input hf hb =>
    rcases hf with ⟨r, rfl⟩
    exact specialization_input f r hb
  | zero =>
    rw [map_zero]
    exact Block.zero.cost_mono (by decide)
  | @linear q r a b qSeen rSeen _ =>
    have result := (mapped qSeen).linear (mapped rSeen) a b
      (combination_degree (degree (priorDegree q qSeen)) (degree (priorDegree r rSeen)))
    simpa [combination] using result.cost_mono (show 0 + 0 + 1 ≤ 2 by decide)
  | @timesVar q v qSeen productBound =>
    by_cases isZero : q = 0
    · simp only [isZero, mul_zero, map_zero]
      exact Block.zero.cost_mono (by decide)
    · have unit := totalDegree_mul_of_isDomain (X_ne_zero (R := F₂) v) isZero
      rw [totalDegree_X] at unit
      have cap := substitution_degree (activation f) (activation_degree f) q
      have qBudget : (map q).totalDegree + 1 ≤ d := by
        change (bind₁ (activation f) q).totalDegree + 1 ≤ d
        omega
      change Block _ _ _ 2 (bind₁ (activation f) (X v * q))
      rw [map_mul, bind₁_X_right]
      exact multiply_linear (mapped qSeen) qBudget (activation_shape f v)
  | normalize prior same hb =>
    exact ((mapped prior).normalize (fun x => by
      simp only [map, eval_substitution]
      exact same (activePoint f x)) (degree hb)).cost_mono (by decide)

theorem specialize_proof (f : Source V m) {d L : Nat}
    (warm : HasProof (Set.range (warmRow f)) d L monitorProduct) :
    HasProof (Set.range (sourceRow f)) d (2 * L) 1 := by
  obtain ⟨lines, valid, last, bound⟩ := warm
  obtain ⟨out, trace, seen, length⟩ := simulate_from (bind₁ (activation f)) valid (.empty)
    (seed := ∅) (by simp) (fun _ _ hd r => specialized_step f hd r)
  have mapped := seen _ last
  have one : bind₁ (activation f) (monitorProduct (V := V) (m := m)) = 1 := by
    simp [monitorProduct, activation]
  rw [one] at mapped
  simp only [List.length_nil, zero_add] at length
  exact ⟨out, trace, mapped, length.trans (Nat.mul_le_mul_left 2 bound)⟩

private theorem monitor_degree : (monitorProduct (V := V) (m := m)).totalDegree ≤ 2 :=
  prod_degree (var_degree _) (var_degree _)

private def liftLine (p : Poly V) : Poly (Variable V m) := monitorProduct * liftPoly p

private theorem lift_degree {p : Poly V} {d : Nat} (bound : p.totalDegree ≤ d) :
    (liftLine (m := m) p).totalDegree ≤ max 6 (d + 2) := by
  have raised : (liftLine (m := m) p).totalDegree ≤ 2 + d :=
    prod_degree monitor_degree ((totalDegree_rename_le Sum.inl _).trans bound)
  omega

private theorem local_proof (f : Source V m) (c : Fin m) {e : Nat} (enough : 6 ≤ e) :
    Block (Set.range (warmRow f)) e ∅ 19 (liftLine (sourceRow f c)) := by
  let A := warmRow f (.inr (c, 0))
  let B := warmRow f (.inr (c, 1))
  let C := warmRow f (.inr (c, 2))
  let a : Poly (Variable V m) := X aVar
  let b : Poly (Variable V m) := X bVar
  let noU : Poly (Variable V m) := 1 - X (uVar c)
  let U₀ := gateFalse f c 0
  let U₁ := gateFalse f c 1
  let U₂ := gateFalse f c 2
  let M := monitorProduct (V := V) (m := m)
  let theory := Set.range (warmRow f)
  have da : a.totalDegree ≤ 1 := var_degree _
  have db : b.totalDegree ≤ 1 := var_degree _
  have du : noU.totalDegree ≤ 1 := complement_degree _
  have d₀ : U₀.totalDegree ≤ 1 := gateFalse_degree f c 0
  have d₁ : U₁.totalDegree ≤ 1 := gateFalse_degree f c 1
  have d₂ : U₂.totalDegree ≤ 1 := gateFalse_degree f c 2
  have dM : M.totalDegree ≤ 2 := monitor_degree
  have init (i : Fin 3) : Block theory e ∅ 1 (warmRow f (.inr (c, i))) :=
    Block.fromAxiom (Set.mem_range_self _) ((warm_row_degree f _).trans (by omega))
  have aB : (a * B).totalDegree ≤ 4 := prod_degree da (warm_row_degree f _)
  have abB : (b * (a * B)).totalDegree ≤ 5 := prod_degree db aB
  have pathB : Block theory e ∅ 3 (b * (a * B)) :=
    ((init 1).timesVar aVar (aB.trans (by omega))).timesVar bVar (abB.trans (by omega))
  have dA : A.totalDegree ≤ 3 := warm_row_degree f _
  have uA : (U₀ * A).totalDegree ≤ 4 := prod_degree d₀ dA
  have nuA : (noU * (U₀ * A)).totalDegree ≤ 5 := prod_degree du uA
  have pathA : Block theory e ∅ 5 (noU * (U₀ * A)) :=
    multiply_linear (multiply_linear (init 0) (by omega) (gate_shape f c 0)) (by omega) (.neg (uVar c))
  have canceled : combination 1 1 (b * (a * B)) (noU * (U₀ * A)) = M * U₀ * noU := by
    simp [A, B, gate0, gate1, combination, a, b, M, monitorProduct, U₀, noU]
    ring
  have base : Block theory e ∅ 9 (M * U₀ * noU) := by
    rw [← canceled]
    exact pathB.linear pathA 1 1 (combination_degree (abB.trans (by omega)) (nuA.trans (by omega)))
  have baseDeg : (M * U₀ * noU).totalDegree ≤ 4 := prod_degree (prod_degree dM d₀) du
  have midDeg : (U₁ * (M * U₀ * noU)).totalDegree ≤ 5 := prod_degree d₁ baseDeg
  have leftDeg : (U₂ * (U₁ * (M * U₀ * noU))).totalDegree ≤ 6 := prod_degree d₂ midDeg
  have left : Block theory e ∅ 13 (U₂ * (U₁ * (M * U₀ * noU))) :=
    multiply_linear (multiply_linear base (by omega) (gate_shape f c 1)) (by omega) (gate_shape f c 2)
  have aC : (a * C).totalDegree ≤ 4 := prod_degree da (warm_row_degree f _)
  have abC : (b * (a * C)).totalDegree ≤ 5 := prod_degree db aC
  have rightDeg : (U₀ * (b * (a * C))).totalDegree ≤ 6 := prod_degree d₀ abC
  have right : Block theory e ∅ 5 (U₀ * (b * (a * C))) :=
    multiply_linear (((init 2).timesVar aVar (aC.trans (by omega))).timesVar bVar (abC.trans (by omega)))
      (by omega) (gate_shape f c 0)
  have done : combination 1 1 (U₂ * (U₁ * (M * U₀ * noU))) (U₀ * (b * (a * C))) =
      liftLine (sourceRow f c) := by
    simp [C, gate2, combination, a, b, M, monitorProduct, U₀, U₁, U₂, noU, liftLine, lift_source_row]
    ring
  rw [← done]
  exact left.linear right 1 1 (combination_degree (leftDeg.trans enough) (rightDeg.trans enough))

private theorem prepare_clauses (f : Source V m) {e : Nat} (enough : 6 ≤ e)
    (selected : List (Fin m)) :
    ∃ lines, Trace (Set.range (warmRow f)) e lines ∧
      (∀ c ∈ selected, liftLine (sourceRow f c) ∈ lines) ∧ lines.length ≤ 19 * selected.length := by
  induction selected with
  | nil => exact ⟨[], .empty, by simp, by simp⟩
  | cons c rest ih =>
    obtain ⟨lines, prior, allIn, cap⟩ := ih
    obtain ⟨out, trace, keeps, seen, length⟩ := local_proof f c enough lines prior (by simp)
    refine ⟨out, trace, ?_, ?_⟩
    · intro j known
      rcases List.mem_cons.mp known with rfl | old
      · exact seen
      · exact keeps _ (allIn j old)
    · simp only [List.length_cons, Nat.mul_succ]
      omega

private theorem lifted_step (f : Source V m) {d : Nat} {known : List (Poly V)} {p : Poly V}
    (priorDegree : ∀ q ∈ known, q.totalDegree ≤ d)
    (step : Rule (Set.range (sourceRow f)) d known p) :
    Block (Set.range (warmRow f)) (max 6 (d + 2))
      (Set.range (fun c => liftLine (sourceRow f c)) ∪ liftLine '' {q | q ∈ known})
      1 (liftLine p) := by
  have mapped {q : Poly V} (h : q ∈ known) :
      Block (Set.range (warmRow f)) (max 6 (d + 2))
        (Set.range (fun c => liftLine (sourceRow f c)) ∪ liftLine '' {q | q ∈ known})
        0 (liftLine q) :=
    Block.known (Or.inr ⟨q, h, rfl⟩)
  cases step with
  | input hx _ =>
    rcases hx with ⟨c, rfl⟩
    exact (Block.known (Or.inl (Set.mem_range_self c))).cost_mono (by decide)
  | zero =>
    simp [liftLine, liftPoly, Block.zero]
  | @linear q r a b qSeen rSeen _ =>
    have same : liftLine (m := m) (combination a b q r) = combination a b (liftLine q) (liftLine r) := by
      simp [combination, liftLine, liftPoly, mul_add]
    rw [same]
    exact (mapped qSeen).linear (mapped rSeen) a b (combination_degree
      (lift_degree (priorDegree _ qSeen)) (lift_degree (priorDegree _ rSeen)))
  | @timesVar q v qSeen dp =>
    have same : liftLine (X v * q) = X (Sum.inl v) * liftLine (m := m) q := by
      simp [liftLine, liftPoly]
      ring
    have dg := lift_degree (m := m) dp
    rw [same] at dg ⊢
    exact (mapped qSeen).timesVar (.inl v) dg
  | @normalize q r prior same bound =>
    exact (mapped prior).normalize (fun x => by
      simp [liftLine, liftPoly, eval_rename, same (x ∘ Sum.inl)]) (lift_degree bound)

theorem lift_proof (f : Source V m) {d L : Nat}
    (source : HasProof (Set.range (sourceRow f)) d L 1) :
    HasProof (Set.range (warmRow f)) (max 6 (d + 2)) (L + 19 * m) monitorProduct := by
  obtain ⟨lines, proof, oneSeen, sourceBound⟩ := source
  obtain ⟨initial, prepared, covers, initialBound⟩ :=
    prepare_clauses f (e := max 6 (d + 2)) (by omega) (List.finRange m)
  have seedReady : ∀ p ∈ Set.range (fun c => liftLine (m := m) (sourceRow f c)), p ∈ initial := by
    rintro _ ⟨c, rfl⟩
    exact covers c (List.mem_finRange c)
  obtain ⟨final, valid, seen, bound⟩ := simulate_from (liftLine (m := m)) proof prepared seedReady
    (overhead := 1) (fun _ _ hd r => lifted_step f hd r)
  have yes := seen 1 oneSeen
  have one : liftLine (m := m) (1 : Poly V) = monitorProduct := by simp [liftLine, liftPoly]
  simp only [one, List.length_finRange, one_mul] at yes initialBound bound
  exact ⟨final, valid, yes, by omega⟩

theorem refutation_sound (f : Source V m) {d L : Nat}
    (source : HasProof (Set.range (sourceRow f)) d L 1) :
    ¬ ∃ x : V → Bool, (AffineHullBlindCNF.sourceCNF f).eval x = true := by
  rintro ⟨x, yes⟩
  obtain ⟨lines, trace, oneSeen, _⟩ := source
  let bits := BooleanWitnessCircuitCNF.inputBits x
  have decoded : AffineHullBlindCNF.decode bits = x := by
    funext v
    simp [bits, AffineHullBlindCNF.decode, BooleanWitnessCircuitCNF.inputBits]
  have models : ∀ p ∈ Set.range (sourceRow f), eval bits p = 0 := by
    rintro _ ⟨c, rfl⟩
    apply (source_row_zero f bits c).mpr
    rw [decoded]
    exact (WideSelectorReduction.source_eval f _).mp yes c
  simpa using trace.sound bits models 1 oneSeen

end

end TernaryMonitorCalculus

#print axioms TernaryMonitorCalculus.specialize_proof
#print axioms TernaryMonitorCalculus.lift_proof
#print axioms TernaryMonitorCalculus.refutation_sound
