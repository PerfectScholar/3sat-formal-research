import Std

/-! Reproduce with Lean 4.19.0: lean BoundaryStates.lean -/

namespace BoundaryStates

def Residual {V : Type} (context : (V → Bool) → Prop) (units : V → Prop)
    (assignment : V → Bool) : Prop :=
  context assignment ∧ ∀ v, units v → assignment v = true

def Closure {V : Type} (context : (V → Bool) → Prop) (units : V → Prop) (v : V) : Prop :=
  ∀ a, Residual context units a → a v = true

theorem residualImpliesIff {V : Type} (context : (V → Bool) → Prop) (s t : V → Prop) :
    (∀ a, Residual context s a → Residual context t a) ↔
    (∀ v, t v → Closure context s v) := by
  constructor
  · intro h v hv a ha
    exact (h a ha).2 v hv
  · intro h a ha
    exact ⟨ha.1, fun v hv => h v hv a ha⟩

/-- The exact state for a fixed exterior context is its positive unit closure. -/
theorem residualEquivalentIffClosure {V : Type} (context : (V → Bool) → Prop)
    (s t : V → Prop) :
    (∀ a, Residual context s a ↔ Residual context t a) ↔
    (∀ v, Closure context s v ↔ Closure context t v) := by
  constructor
  · intro h v
    exact ⟨fun hs a ha => hs a ((h a).mpr ha), fun ht a ha => ht a ((h a).mp ha)⟩
  · intro h a
    constructor
    · intro hs
      exact ⟨hs.1, fun v hv => ((h v).mpr (fun b hb => hb.2 v hv)) a hs⟩
    · intro ht
      exact ⟨ht.1, fun v hv => ((h v).mp (fun b hb => hb.2 v hv)) a ht⟩

def Cross {L R : Type} (edge : L → R → Prop) (a : L → Bool) (b : R → Bool) : Prop :=
  ∀ l r, edge l r → a l = true ∨ b r = true

def Required {L R : Type} (edge : L → R → Prop) (a : L → Bool) (r : R) : Prop :=
  ∃ l, edge l r ∧ a l = false

/-- A positive crossing clause only leaves a positive unit when its left literal fails. -/
theorem crossIffRequired {L R : Type} (edge : L → R → Prop)
    (a : L → Bool) (b : R → Bool) :
    Cross edge a b ↔ ∀ r, Required edge a r → b r = true := by
  constructor
  · intro h r
    rintro ⟨l, he, ha⟩
    rcases h l r he with yes | yes
    · simp [ha] at yes
    · exact yes
  · intro h l r he
    cases ha : a l
    · exact Or.inr (h r ⟨l, he, ha⟩)
    · exact Or.inl rfl

def AllTrue {V : Type} (a : V → Bool) : Prop :=
  ∀ v, a v = true

def AtMostOneZero {V : Type} (a : V → Bool) : Prop :=
  ∀ u v, u ≠ v → a u = true ∨ a v = true

def CliqueResidual {L R : Type} (a : L → Bool) (b : R → Bool) : Prop :=
  AtMostOneZero a ∧ AtMostOneZero b ∧ Cross (fun _ _ => True) a b

theorem allTrue_atMostOne {V : Type} {a : V → Bool} (h : AllTrue a) :
    AtMostOneZero a := fun u _ _ => Or.inl (h u)

/-- A complete graph of positive clauses has at most three residual states at any cut. -/
theorem cliqueThreeStates {L R : Type} (a : L → Bool) :
    (∀ b : R → Bool, CliqueResidual a b ↔ AtMostOneZero b) ∨
    (∀ b : R → Bool, CliqueResidual a b ↔ AllTrue b) ∨
    (∀ b, ¬ CliqueResidual (R := R) a b) := by
  classical
  by_cases hAll : AllTrue a
  · apply Or.inl
    intro b
    exact ⟨fun h => h.2.1, fun h => ⟨allTrue_atMostOne hAll, h, fun l _ _ => Or.inl (hAll l)⟩⟩
  · apply Or.inr
    by_cases hAtMost : AtMostOneZero a
    · apply Or.inl
      have hZero : ∃ l, a l = false := by
        by_cases existsZero : ∃ l, a l = false
        · exact existsZero
        · exfalso
          apply hAll
          intro l
          cases h : a l
          · exact False.elim (existsZero ⟨l, h⟩)
          · rfl
      obtain ⟨l, hl⟩ := hZero
      intro b
      constructor
      · intro h r
        exact (crossIffRequired _ _ _).mp h.2.2 r ⟨l, True.intro, hl⟩
      · intro hb
        exact ⟨hAtMost, allTrue_atMostOne hb, fun _ r _ => Or.inr (hb r)⟩
    · exact Or.inr (fun _ h => hAtMost h.1)

theorem matchingTest {V : Type} [DecidableEq V] (a : V → Bool) (i : V) :
    Cross Eq a (fun j => if j = i then false else true) ↔ a i = true := by
  constructor
  · intro h
    simpa using h i i rfl
  · intro h l r hlr
    subst r
    by_cases hi : l = i
    · subst l
      exact Or.inl h
    · exact Or.inr (by simp [hi])

/-- A matching across the chosen cut has a different residual for every left assignment. -/
theorem matchingPatternsSeparated {V : Type} {x y : V → Bool}
    (h : ∃ i, x i ≠ y i) :
    ∃ b : V → Bool, ¬ (Cross Eq x b ↔ Cross Eq y b) := by
  classical
  obtain ⟨i, hi⟩ := h
  refine ⟨fun j => if j = i then false else true, ?_⟩
  rw [matchingTest x i, matchingTest y i]
  cases hx : x i <;> cases hy : y i <;> simp_all

def majority (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem majorityFirstSecond (a b c value : Bool) (ha : a = value) (hb : b = value) :
    majority a b c = value := by
  subst a
  subst b
  cases value <;> cases c <;> decide

theorem majorityFirstThird (a b c value : Bool) (ha : a = value) (hc : c = value) :
    majority a b c = value := by
  subst a
  subst c
  cases value <;> cases b <;> decide

theorem majoritySecondThird (a b c value : Bool) (hb : b = value) (hc : c = value) :
    majority a b c = value := by
  subst b
  subst c
  cases value <;> cases a <;> decide

abbrev Binding (V : Type) := V × Bool

def Fits {V : Type} (a : V → Bool) (p : List (Binding V)) : Prop :=
  ∀ b ∈ p, a b.1 = b.2

def PairTests {V : Type} (models : (V → Bool) → Prop) (p : List (Binding V)) : Prop :=
  ∀ check : List (Binding V), check.length ≤ 2 → (∀ b ∈ check, b ∈ p) →
    ∃ a, models a ∧ Fits a check

def MajorityClosed {V : Type} (models : (V → Bool) → Prop) : Prop :=
  ∀ a b c, models a → models b → models c →
    models (fun v => majority (a v) (b v) (c v))

theorem restrictPairTests {V : Type} {models : (V → Bool) → Prop}
    {p q : List (Binding V)} (known : PairTests models p) (sub : ∀ b ∈ q, b ∈ p) :
    PairTests models q := fun test length inside => known test length (fun b hb => sub b (inside b hb))

/-- For a majority-closed model set, all unary and binary checks suffice. -/
theorem extendFromPairTests {V : Type} (models : (V → Bool) → Prop)
    (closed : MajorityClosed models) (bindings : List (Binding V))
    (tests : PairTests models bindings) : ∃ a, models a ∧ Fits a bindings := by
  cases bindings with
  | nil => exact tests [] (by simp) (by simp)
  | cons p rest =>
    cases rest with
    | nil => exact tests [p] (by simp) (fun _ h => h)
    | cons q tail =>
      cases tail with
      | nil => exact tests [p, q] (by simp) (fun _ h => h)
      | cons r tail =>
        have subX : ∀ b ∈ q :: r :: tail, b ∈ p :: q :: r :: tail :=
          fun b h => List.mem_cons_of_mem p h
        have subY : ∀ b ∈ p :: r :: tail, b ∈ p :: q :: r :: tail := by
          intro b hb
          rcases List.mem_cons.mp hb with same | rest
          · exact List.mem_cons.mpr (Or.inl same)
          · exact List.mem_cons_of_mem p (List.mem_cons_of_mem q rest)
        have subZ : ∀ b ∈ p :: q :: tail, b ∈ p :: q :: r :: tail := by
          intro b hb
          rcases List.mem_cons.mp hb with same | rest
          · exact List.mem_cons.mpr (Or.inl same)
          · rcases List.mem_cons.mp rest with same | rest
            · exact List.mem_cons_of_mem p (List.mem_cons.mpr (Or.inl same))
            · exact List.mem_cons_of_mem p (List.mem_cons_of_mem q (List.mem_cons_of_mem r rest))
        obtain ⟨x, mx, fx⟩ := extendFromPairTests models closed (q :: r :: tail) (restrictPairTests tests subX)
        obtain ⟨y, my, fy⟩ := extendFromPairTests models closed (p :: r :: tail) (restrictPairTests tests subY)
        obtain ⟨z, mz, fz⟩ := extendFromPairTests models closed (p :: q :: tail) (restrictPairTests tests subZ)
        refine ⟨fun i => majority (x i) (y i) (z i), closed x y z mx my mz, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with same | rest
        · subst b
          exact majoritySecondThird _ _ _ _ (fy p (by simp)) (fz p (by simp))
        · rcases List.mem_cons.mp rest with same | rest
          · subst b
            exact majorityFirstThird _ _ _ _ (fx q (by simp)) (fz q (by simp))
          · rcases List.mem_cons.mp rest with same | rest
            · subst b
              exact majorityFirstSecond _ _ _ _ (fx r (by simp)) (fy r (by simp))
            · exact majorityFirstSecond _ _ _ _
                (fx b (List.mem_cons_of_mem q (List.mem_cons_of_mem r rest)))
                (fy b (List.mem_cons_of_mem p (List.mem_cons_of_mem r rest)))
termination_by bindings.length

def TwoCNF {V : Type} (clauses : List (Binding V × Binding V)) (a : V → Bool) : Prop :=
  ∀ cl ∈ clauses, a cl.1.1 = cl.1.2 ∨ a cl.2.1 = cl.2.2

private theorem binaryMajority (a b c d e f s t : Bool)
    (aOK : a = s ∨ d = t) (bOK : b = s ∨ e = t) (cOK : c = s ∨ f = t) :
    majority a b c = s ∨ majority d e f = t := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases s <;> cases t <;> simp_all [majority]

theorem twoCNFMajorityClosed {V : Type} (clauses : List (Binding V × Binding V)) :
    MajorityClosed (TwoCNF clauses) := by
  intro a b c ha hb hc clause inside
  exact binaryMajority _ _ _ _ _ _ _ _ (ha clause inside) (hb clause inside) (hc clause inside)

theorem twoCNFExtendsIffPairs {V : Type} (clauses : List (Binding V × Binding V))
    (bindings : List (Binding V)) :
    (∃ a, TwoCNF clauses a ∧ Fits a bindings) ↔ PairTests (TwoCNF clauses) bindings := by
  constructor
  · rintro ⟨a, ma, fits⟩ check _ sub
    exact ⟨a, ma, fun b hb => fits b (sub b hb)⟩
  · exact extendFromPairTests (TwoCNF clauses) (twoCNFMajorityClosed clauses) bindings

/-- Existentially split a four-literal guarded clause into two 3-CNF clauses. -/
theorem splitGuardedClause (g a b c : Bool) :
    (∃ q : Bool, (g = true ∨ a = true ∨ q = true) ∧
      (q = false ∨ b = true ∨ c = true)) ↔ g = true ∨ a = true ∨ b = true ∨ c = true := by
  constructor
  · rintro ⟨q, left, right⟩
    rcases left with hg | ha | hq
    · exact Or.inl hg
    · exact Or.inr (Or.inl ha)
    · rcases right with hq' | hb | hc
      · simp [hq] at hq'
      · exact Or.inr (Or.inr (Or.inl hb))
      · exact Or.inr (Or.inr (Or.inr hc))
  · rintro (hg | ha | hb | hc)
    · exact ⟨false, Or.inl hg, Or.inl rfl⟩
    · exact ⟨false, Or.inr (Or.inl ha), Or.inl rfl⟩
    · exact ⟨true, Or.inr (Or.inr rfl), Or.inr (Or.inl hb)⟩
    · exact ⟨true, Or.inr (Or.inr rfl), Or.inr (Or.inr hc)⟩

/-- Guarding an arbitrary formula makes its guard forced exactly when it is unsatisfiable. -/
theorem guardForcedIffNoModel {A : Type} (model : A → Prop) :
    (∀ (g : Bool) (a : A), (g = true ∨ model a) → g = true) ↔ ¬ ∃ a, model a := by
  constructor
  · rintro h ⟨a, ha⟩
    exact Bool.false_ne_true (h false a (Or.inr ha))
  · intro impossible g a h
    exact h.elim id (fun ha => False.elim (impossible ⟨a, ha⟩))

/-- Requiring zeros in a positive OR is extendible exactly when one coordinate remains. -/
theorem positiveOrExtendsIffMissing {V : Type} (zeros : V → Prop) :
    (∃ a : V → Bool, (∃ v, a v = true) ∧ ∀ v, zeros v → a v = false) ↔
    (∃ v, ¬ zeros v) := by
  classical
  constructor
  · rintro ⟨a, ⟨i, hi⟩, hz⟩
    exact ⟨i, fun fixed => Bool.false_ne_true ((hz i fixed).symm.trans hi)⟩
  · rintro ⟨i, hi⟩
    refine ⟨fun v => if v = i then true else false, ⟨i, by simp⟩, ?_⟩
    intro v hv
    have ne : v ≠ i := fun eq => hi (eq ▸ hv)
    simp [ne]

def Extends {V : Type} (models : (V → Bool) → Prop) (p : List (Binding V)) : Prop :=
  ∃ a, models a ∧ Fits a p

def ForcesLiteral {V : Type} (models : (V → Bool) → Prop) (p : List (Binding V))
    (b : Binding V) : Prop :=
  ∀ a, models a → Fits a p → a b.1 = b.2

/-- Signed closures are exact summaries for constraints that fix literals. -/
theorem signedClosureEquivalence {V : Type} (models : (V → Bool) → Prop)
    (s t : List (Binding V)) :
    (∀ a, (models a ∧ Fits a s) ↔ (models a ∧ Fits a t)) ↔
    (∀ b, ForcesLiteral models s b ↔ ForcesLiteral models t b) := by
  constructor
  · intro equiv b
    exact ⟨fun f a hm ht => f a hm ((equiv a).mpr ⟨hm, ht⟩).2,
      fun f a hm hs => f a hm ((equiv a).mp ⟨hm, hs⟩).2⟩
  · intro same a
    constructor
    · rintro ⟨hm, hs⟩
      exact ⟨hm, fun b hb => ((same b).mpr (fun _ _ fit => fit b hb)) a hm hs⟩
    · rintro ⟨hm, ht⟩
      exact ⟨hm, fun b hb => ((same b).mp (fun _ _ fit => fit b hb)) a hm ht⟩
def flip {V : Type} (b : Binding V) : Binding V := (b.1, !b.2)

theorem fitsAppend {V : Type} (a : V → Bool) (s t : List (Binding V)) :
    Fits a (s ++ t) ↔ Fits a s ∧ Fits a t := by
  constructor
  · intro f
    exact ⟨fun b hb => f b (List.mem_append.mpr (Or.inl hb)),
      fun b hb => f b (List.mem_append.mpr (Or.inr hb))⟩
  · rintro ⟨fs, ft⟩ b hb
    exact (List.mem_append.mp hb).elim (fs b) (ft b)

theorem fitsPair {V : Type} (a : V → Bool) (u v : Binding V) :
    Fits a [u, v] ↔ a u.1 = u.2 ∧ a v.1 = v.2 := by
  constructor
  · intro f
    exact ⟨f u (by simp), f v (by simp)⟩
  · rintro ⟨hu, hv⟩ b hb
    simp at hb
    rcases hb with rfl | rfl
    · exact hu
    · exact hv

private theorem bitOfNe (x b : Bool) (ne : x ≠ b) : x = !b := by
  cases x <;> cases b <;> simp_all

private theorem opposed (x b : Bool) (one : x = !b) (other : x = b) : False := by
  cases b <;> simp_all

theorem feasibleFromPairs {V : Type} {models : (V → Bool) → Prop}
    {p : List (Binding V)} (closed : MajorityClosed models) (hasModel : ∃ a, models a)
    (pairs : ∀ u v, u ∈ p → v ∈ p → Extends models [u, v]) : Extends models p := by
  apply extendFromPairTests models closed p
  intro check short inside
  cases check with
  | nil =>
    obtain ⟨a, h⟩ := hasModel
    exact ⟨a, h, by simp [Fits]⟩
  | cons u rest =>
    have hu := inside u (by simp)
    cases rest with
    | nil =>
      obtain ⟨a, ha, hfit⟩ := pairs u u hu hu
      refine ⟨a, ha, ?_⟩
      intro b hb
      exact hfit b (by simpa using hb)
    | cons v rest =>
      cases rest with
      | nil => exact pairs u v hu (inside v (by simp))
      | cons w rest => simp at short

/-- Two individually feasible sets of assumptions are jointly feasible exactly
    when their forced signed literals have no opposite pair. -/
theorem mergeFeasibleIff {V : Type} {models : (V → Bool) → Prop}
    (closed : MajorityClosed models) (s t : List (Binding V))
    (left : Extends models s) (right : Extends models t) :
    Extends models (s ++ t) ↔
      ¬ ∃ b, ForcesLiteral models s (flip b) ∧ ForcesLiteral models t b := by
  classical
  constructor
  · rintro ⟨a, ma, fits⟩ ⟨b, leftForce, rightForce⟩
    obtain ⟨fitLeft, fitRight⟩ := (fitsAppend a s t).mp fits
    exact opposed _ _ (leftForce a ma fitLeft) (rightForce a ma fitRight)
  · intro noConflict
    have fromOneSide (p : List (Binding V)) (valid : Extends models p)
        (u v : Binding V) (hu : u ∈ p) (hv : v ∈ p) : Extends models [u, v] := by
      obtain ⟨a, ma, fits⟩ := valid
      exact ⟨a, ma, (fitsPair a u v).mpr ⟨fits u hu, fits v hv⟩⟩
    have cross (u v : Binding V) (hu : u ∈ s) (hv : v ∈ t) : Extends models [u, v] := by
      by_cases existsPair : Extends models [u, v]
      · exact existsPair
      · exfalso
        apply noConflict
        refine ⟨v, ?_, fun a _ va => va v hv⟩
        intro a ma fa
        apply bitOfNe
        intro h
        exact existsPair ⟨a, ma, (fitsPair a u v).mpr ⟨fa u hu, h⟩⟩
    have base : ∃ a, models a := by
      obtain ⟨a, ma, _⟩ := left
      exact ⟨a, ma⟩
    apply feasibleFromPairs closed base
    intro u v hu hv
    rcases List.mem_append.mp hu with hu | hu <;> rcases List.mem_append.mp hv with hv | hv
    · exact fromOneSide s left u v hu hv
    · exact cross u v hu hv
    · obtain ⟨b, mb, bf⟩ := cross v u hv hu
      have h := (fitsPair b v u).mp bf
      exact ⟨b, mb, (fitsPair b u v).mpr ⟨h.2, h.1⟩⟩
    · exact fromOneSide t right u v hu hv

private theorem witnessIfUnforced {V : Type} {models : (V → Bool) → Prop}
    {s : List (Binding V)} {b : Binding V} (hf : ¬ ForcesLiteral models s b) :
    ∃ a, models a ∧ Fits a s ∧ a b.1 = !b.2 := by
  classical
  by_cases hw : ∃ a, models a ∧ Fits a s ∧ a b.1 = !b.2
  · exact hw
  · exfalso
    apply hf
    intro a ha fit
    by_cases agrees : a b.1 = b.2
    · exact agrees
    · exact False.elim (hw ⟨a, ha, fit, bitOfNe _ _ agrees⟩)

/-- A feasible merge adds no new forced literal beyond the two child closures. -/
theorem mergeForcesIff {V : Type} {models : (V → Bool) → Prop}
    (closed : MajorityClosed models) (s t : List (Binding V)) (b : Binding V)
    (compatible : Extends models (s ++ t)) :
    ForcesLiteral models (s ++ t) b ↔ ForcesLiteral models s b ∨ ForcesLiteral models t b := by
  classical
  constructor
  · intro h
    by_cases hs : ForcesLiteral models s b
    · exact Or.inl hs
    · by_cases ht : ForcesLiteral models t b
      · exact Or.inr ht
      · exfalso
        obtain ⟨x, mx, xs, xn⟩ := witnessIfUnforced hs
        obtain ⟨y, my, yt, yn⟩ := witnessIfUnforced ht
        obtain ⟨z, mz, zf⟩ := compatible
        obtain ⟨zs, zt⟩ := (fitsAppend z s t).mp zf
        let w (i : V) := majority (x i) (y i) (z i)
        have fitS : Fits w s := fun p hp => majorityFirstThird _ _ _ _ (xs p hp) (zs p hp)
        have fitT : Fits w t := fun p hp => majoritySecondThird _ _ _ _ (yt p hp) (zt p hp)
        have yes := h w (closed x y z mx my mz) ((fitsAppend w s t).mpr ⟨fitS, fitT⟩)
        exact opposed _ _ (majorityFirstSecond _ _ _ _ xn yn) yes
  · intro h a ma af
    obtain ⟨fitLeft, fitRight⟩ := (fitsAppend a s t).mp af
    exact h.elim (fun hs => hs a ma fitLeft) (fun ht => ht a ma fitRight)
def HasMergeLaw {V : Type} (models : (V → Bool) → Prop) : Prop :=
  (∀ s t : List (Binding V), Extends models s → Extends models t →
    (Extends models (s ++ t) ↔
      ¬ ∃ b, ForcesLiteral models s (flip b) ∧ ForcesLiteral models t b)) ∧
  (∀ (s t : List (Binding V)) (b : Binding V), Extends models (s ++ t) →
    (ForcesLiteral models (s ++ t) b ↔ ForcesLiteral models s b ∨ ForcesLiteral models t b))

private theorem mergeTriple {V : Type} {models : (V → Bool) → Prop}
    (law : HasMergeLaw models) (s t u : List (Binding V))
    (st : Extends models (s ++ t)) (su : Extends models (s ++ u))
    (tu : Extends models (t ++ u)) : Extends models ((s ++ t) ++ u) := by
  have uExtends : Extends models u := by
    obtain ⟨a, ha, fit⟩ := su
    exact ⟨a, ha, ((fitsAppend a s u).mp fit).2⟩
  apply (law.1 (s ++ t) u st uExtends).mpr
  rintro ⟨b, fromST, fromU⟩
  rcases (law.2 s t (flip b) st).mp fromST with fromS | fromT
  · obtain ⟨a, ha, fit⟩ := su
    obtain ⟨hs, hu⟩ := (fitsAppend a s u).mp fit
    exact opposed _ _ (fromS a ha hs) (fromU a ha hu)
  · obtain ⟨a, ha, fit⟩ := tu
    obtain ⟨ht, hu⟩ := (fitsAppend a t u).mp fit
    exact opposed _ _ (fromT a ha ht) (fromU a ha hu)

private def pairBindings {V : Type} (vars : List V) (x y target : V → Bool) :
    List (Binding V) :=
  (vars.filter (fun v => (x v == target v) && (y v == target v))).map (fun v => (v, target v))

private theorem pairFits {V : Type} (vars : List V) (x y target : V → Bool) :
    Fits x (pairBindings vars x y target) ∧ Fits y (pairBindings vars x y target) := by
  constructor
  · intro binding hb
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    have ht := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hv).2).1
    simpa using ht
  · intro binding hb
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    have ht := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hv).2).2
    simpa using ht

private theorem pairMem {V : Type} (vars : List V) (x y target : V → Bool)
    (v : V) (hv : v ∈ vars) (hx : x v = target v) (hy : y v = target v) :
    (v, target v) ∈ pairBindings vars x y target :=
  List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, by simp [hx, hy]⟩, rfl⟩

private theorem somePairAgrees (x y z : Bool) :
    (x = majority x y z ∧ y = majority x y z) ∨
    (x = majority x y z ∧ z = majority x y z) ∨
    (y = majority x y z ∧ z = majority x y z) := by
  cases x <;> cases y <;> cases z <;> decide

/-- On a finite Boolean domain, majority closure is necessary and sufficient
    for the exact rule "check for opposite forced literals, then take the union." -/
theorem mergeLawIffMajority {V : Type} (vars : List V) (covers : ∀ v, v ∈ vars)
    (models : (V → Bool) → Prop) :
    HasMergeLaw models ↔ MajorityClosed models := by
  constructor
  · intro law x y z hx hy hz
    let target (v : V) := majority (x v) (y v) (z v)
    let s := pairBindings vars x y target
    let t := pairBindings vars x z target
    let u := pairBindings vars y z target
    have hs := pairFits vars x y target
    have ht := pairFits vars x z target
    have hu := pairFits vars y z target
    have st : Extends models (s ++ t) := ⟨x, hx, (fitsAppend x s t).mpr ⟨hs.1, ht.1⟩⟩
    have su : Extends models (s ++ u) := ⟨y, hy, (fitsAppend y s u).mpr ⟨hs.2, hu.1⟩⟩
    have tu : Extends models (t ++ u) := ⟨z, hz, (fitsAppend z t u).mpr ⟨ht.2, hu.2⟩⟩
    obtain ⟨a, ha, fit⟩ := mergeTriple law s t u st su tu
    have heq : a = target := by
      funext v
      apply fit (v, target v)
      rcases somePairAgrees (x v) (y v) (z v) with h | h | h
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
          (Or.inl (pairMem vars x y target v (covers v) h.1 h.2))))
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
          (Or.inr (pairMem vars x z target v (covers v) h.1 h.2))))
      · exact List.mem_append.mpr (Or.inr (pairMem vars y z target v (covers v) h.1 h.2))
    change models target
    rw [← heq]
    exact ha
  · intro closed
    exact ⟨fun s t hs ht => mergeFeasibleIff closed s t hs ht,
      fun s t b h => mergeForcesIff closed s t b h⟩
end BoundaryStates

#print axioms BoundaryStates.residualEquivalentIffClosure
#print axioms BoundaryStates.cliqueThreeStates
#print axioms BoundaryStates.matchingPatternsSeparated
#print axioms BoundaryStates.twoCNFExtendsIffPairs
#print axioms BoundaryStates.splitGuardedClause
#print axioms BoundaryStates.guardForcedIffNoModel
#print axioms BoundaryStates.positiveOrExtendsIffMissing

#print axioms BoundaryStates.mergeFeasibleIff
#print axioms BoundaryStates.mergeForcesIff

#print axioms BoundaryStates.mergeLawIffMajority

#print axioms BoundaryStates.signedClosureEquivalence
