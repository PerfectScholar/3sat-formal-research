import TernaryMonitorCertificates

/-! Lists of polynomial-calculus lines with a Boolean normalization rule. -/

namespace BooleanPolynomialCalculus

open AffinePivotDefect (F₂)
open TernaryMonitorCertificates (Poly)
open MvPolynomial

noncomputable section

variable {V W : Type}

def combination (a b : F₂) (p q : Poly V) : Poly V := a • p + b • q

theorem combination_degree {a b : F₂} {p q : Poly V} {d : Nat}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    (combination a b p q).totalDegree ≤ d :=
  (totalDegree_add _ _).trans (max_le
    ((totalDegree_smul_le a p).trans hp) ((totalDegree_smul_le b q).trans hq))

inductive Rule (axioms : Set (Poly V)) (d : Nat) (known : List (Poly V)) : Poly V → Prop
  | input {p} : p ∈ axioms → p.totalDegree ≤ d → Rule axioms d known p
  | zero : Rule axioms d known 0
  | linear {p q} (a b : F₂) : p ∈ known → q ∈ known →
      (combination a b p q).totalDegree ≤ d → Rule axioms d known (combination a b p q)
  | timesVar {p} (v : V) : p ∈ known →
      (X v * p).totalDegree ≤ d → Rule axioms d known (X v * p)
  | normalize {p q} : p ∈ known → (∀ x : V → F₂, eval x p = eval x q) →
      q.totalDegree ≤ d → Rule axioms d known q

theorem Rule.degree {axioms : Set (Poly V)} {d : Nat} {known : List (Poly V)} {p : Poly V}
    (step : Rule axioms d known p) : p.totalDegree ≤ d := by
  cases step
  · assumption
  · simp
  · assumption
  · assumption
  · assumption

inductive Trace (axioms : Set (Poly V)) (d : Nat) : List (Poly V) → Prop
  | empty : Trace axioms d []
  | push {known p} : Trace axioms d known → Rule axioms d known p → Trace axioms d (p :: known)

theorem Trace.degree {axioms : Set (Poly V)} {d : Nat} {known : List (Poly V)}
    (trace : Trace axioms d known) : ∀ p ∈ known, p.totalDegree ≤ d := by
  induction trace with
  | empty => simp
  | push trace step ih =>
    intro p seen
    rcases List.mem_cons.mp seen with rfl | prior
    · exact step.degree
    · exact ih p prior

theorem Trace.sound {axioms : Set (Poly V)} {d : Nat} {known : List (Poly V)}
    (trace : Trace axioms d known) (x : V → F₂) (model : ∀ p ∈ axioms, eval x p = 0) :
    ∀ p ∈ known, eval x p = 0 := by
  induction trace with
  | empty => simp
  | push trace step ih =>
    intro p seen
    rcases List.mem_cons.mp seen with rfl | prior
    · cases step with
      | input premise _ => exact model _ premise
      | zero => simp
      | linear a b left right _ =>
        simp [combination, ih _ left, ih _ right]
      | timesVar v prior _ => simp [ih _ prior]
      | normalize prior equal _ => rw [← equal x, ih _ prior]
    · exact ih p prior

def HasProof (axioms : Set (Poly V)) (d n : Nat) (p : Poly V) : Prop :=
  ∃ ls, Trace axioms d ls ∧ p ∈ ls ∧ ls.length ≤ n

/-- A fragment may refer to its listed premises without copying their derivations. -/
def Block (axioms : Set (Poly V)) (d : Nat) (assumed : Set (Poly V)) (cost : Nat) (p : Poly V) : Prop :=
  ∀ ls, Trace axioms d ls → (∀ q ∈ assumed, q ∈ ls) →
    ∃ out, Trace axioms d out ∧ (∀ q ∈ ls, q ∈ out) ∧ p ∈ out ∧ out.length ≤ ls.length + cost

namespace Block

variable {axioms assumed : Set (Poly V)} {d a b : Nat} {p q r : Poly V}

theorem ofRule (step : ∀ ls, (∀ z ∈ assumed, z ∈ ls) → Rule axioms d ls p) :
    Block axioms d assumed 1 p := by
  intro ls trace approx
  exact ⟨p :: ls, trace.push (step ls approx), fun z hz => List.mem_cons_of_mem _ hz,
    List.mem_cons_self, by simp⟩

theorem known (prior : p ∈ assumed) : Block axioms d assumed 0 p :=
  fun ls trace approx => ⟨ls, trace, fun _ h => h, approx p prior, by simp⟩

theorem fromAxiom (input : p ∈ axioms) (bound : p.totalDegree ≤ d) :
    Block axioms d assumed 1 p :=
  ofRule fun _ _ => .input input bound

theorem zero : Block axioms d assumed 1 0 :=
  ofRule fun _ _ => .zero

theorem cost_mono (block : Block axioms d assumed a p) (larger : a ≤ b) : Block axioms d assumed b p := by
  intro ls trace approx
  obtain ⟨out, there, keeps, seen, bound⟩ := block ls trace approx
  exact ⟨out, there, keeps, seen, bound.trans (Nat.add_le_add_left larger _)⟩

theorem next (block : Block axioms d assumed a p)
    (step : ∀ ls, p ∈ ls → Rule axioms d ls q) : Block axioms d assumed (a + 1) q := by
  intro ls trace approx
  obtain ⟨out, there, keeps, seen, bound⟩ := block ls trace approx
  refine ⟨q :: out, there.push (step out seen), fun z hz => List.mem_cons_of_mem _ (keeps z hz),
    List.mem_cons_self, ?_⟩
  simp only [List.length_cons]
  omega

theorem next_with_both (block : Block axioms d assumed a p)
    (first : ∀ ls, p ∈ ls → Rule axioms d ls q)
    (second : ∀ ls, p ∈ ls → q ∈ ls → Rule axioms d ls r) :
    Block axioms d assumed (a + 2) r := by
  intro ls trace approx
  obtain ⟨out, there, keeps, seen, bound⟩ := block ls trace approx
  have qTrace := there.push (first out seen)
  have rTrace := qTrace.push (second (q :: out) (List.mem_cons_of_mem q seen) List.mem_cons_self)
  refine ⟨r :: q :: out, rTrace, fun z hz => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (keeps z hz)),
    List.mem_cons_self, ?_⟩
  simp only [List.length_cons]
  omega

theorem linear (left : Block axioms d assumed a p) (right : Block axioms d assumed b q)
    (s t : F₂) (bound : (combination s t p q).totalDegree ≤ d) :
    Block axioms d assumed (a + b + 1) (combination s t p q) := by
  intro ls trace approx
  obtain ⟨first, firstTrace, preserves, pSeen, firstBound⟩ := left ls trace approx
  obtain ⟨second, secondTrace, keepsFirst, qSeen, secondBound⟩ :=
    right first firstTrace (fun z hz => preserves z (approx z hz))
  refine ⟨_ :: second, secondTrace.push (.linear s t (keepsFirst p pSeen) qSeen bound),
    fun z hz => List.mem_cons_of_mem _ (keepsFirst z (preserves z hz)), List.mem_cons_self, ?_⟩
  simp only [List.length_cons]
  omega

theorem timesVar (block : Block axioms d assumed a p) (v : V) (bound : (X v * p).totalDegree ≤ d) :
    Block axioms d assumed (a + 1) (X v * p) :=
  block.next fun _ seen => .timesVar v seen bound

theorem normalize (block : Block axioms d assumed a p)
    (equal : ∀ x : V → F₂, eval x p = eval x q) (bound : q.totalDegree ≤ d) :
    Block axioms d assumed (a + 1) q :=
  block.next fun _ seen => .normalize seen equal bound

theorem toProof (block : Block axioms d ∅ a p) : HasProof axioms d a p := by
  obtain ⟨out, trace, _, present, bound⟩ := block [] .empty (by simp)
  exact ⟨out, trace, present, by simpa using bound⟩

end Block

theorem simulate_from {axioms : Set (Poly V)} {target seed : Set (Poly W)}
    {d e overhead : Nat} {ls : List (Poly V)} {initial : List (Poly W)}
    (transform : Poly V → Poly W) (input : Trace axioms d ls)
    (prepared : Trace target e initial) (available : ∀ q ∈ seed, q ∈ initial)
    (simulateStep : ∀ known p, (∀ q ∈ known, q.totalDegree ≤ d) → Rule axioms d known p →
      Block target e (seed ∪ transform '' {q | q ∈ known}) overhead (transform p)) :
    ∃ out, Trace target e out ∧ (∀ p ∈ ls, transform p ∈ out) ∧
      out.length ≤ initial.length + overhead * ls.length := by
  have go : ∀ {src}, Trace axioms d src →
      ∃ done, Trace target e done ∧ (∀ q ∈ initial, q ∈ done) ∧
        (∀ q ∈ src, transform q ∈ done) ∧
        done.length ≤ initial.length + overhead * src.length := by
    intro src hsrc
    induction hsrc with
    | empty => exact ⟨initial, prepared, fun _ h => h, by simp, by simp⟩
    | @push prev q pre qRule preIH =>
      obtain ⟨done, doneTrace, keepsInitial, doneMap, len⟩ := preIH
      have needs (z : Poly W) (hz : z ∈ seed ∪ transform '' {r | r ∈ prev}) : z ∈ done := by
        rcases hz with h | ⟨r, hr, rfl⟩
        · exact keepsInitial z (available z h)
        · exact doneMap r hr
      obtain ⟨next, nextTrace, keeps, seen, cost⟩ :=
        simulateStep prev q pre.degree qRule done doneTrace needs
      refine ⟨next, nextTrace, fun z hz => keeps z (keepsInitial z hz), ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | old
        · exact seen
        · exact keeps _ (doneMap z old)
      · simp only [List.length_cons, Nat.mul_succ]
        omega
  obtain ⟨res, resTrace, _, resMap, resLen⟩ := go input
  exact ⟨res, resTrace, resMap, resLen⟩

end
end BooleanPolynomialCalculus
