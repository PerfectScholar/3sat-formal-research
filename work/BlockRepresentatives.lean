import GuardedAffineResearch

/-!
Lean 4.19.0.
Compile GuardedAffineResearch.lean to an .olean first and include that directory
in LEAN_PATH. Then run: lean BlockRepresentatives.lean
-/

namespace BlockRepresentatives

def Dominates {B A : Type} (residual : B → A → Prop) (source target : B) : Prop :=
  ∀ a, residual source a → residual target a

def Maximal {B A : Type} (residual : B → A → Prop) (p : B) : Prop :=
  ∀ q, Dominates residual p q → Dominates residual q p

def Covers {B A : Type} (residual : B → A → Prop) (keep : B → Prop) : Prop :=
  ∀ b, ∃ c, keep c ∧ Dominates residual b c

theorem dominatesTrans {B A : Type} {residual : B → A → Prop} {p q r : B}
    (pq : Dominates residual p q) (qr : Dominates residual q r) :
    Dominates residual p r := fun a h => qr a (pq a h)

/-- Directional implication suffices to discard a branch, with arbitrary
    outside constraints on the untouched variables. -/
theorem satisfiableIffRepresentatives {B A : Type} (residual : B → A → Prop)
    (outside : A → Prop) (keep : B → Prop) (covered : Covers residual keep) :
    (∃ a b, residual b a ∧ outside a) ↔
      (∃ a b, keep b ∧ residual b a ∧ outside a) := by
  constructor
  · rintro ⟨a, b, valid, common⟩
    obtain ⟨c, retained, transfer⟩ := covered b
    exact ⟨a, c, retained, transfer a valid, common⟩
  · rintro ⟨a, b, _, valid, common⟩
    exact ⟨a, b, valid, common⟩

/-- Exact pruning across every outside context only requires collective cover,
    a weaker condition than one dominating representative per source. -/
theorem allContextsIffCollectiveCover {B A : Type} (residual : B → A → Prop)
    (keep : B → Prop) :
    (∀ outside : A → Prop, (∃ a b, residual b a ∧ outside a) ↔
      (∃ a b, keep b ∧ residual b a ∧ outside a)) ↔
    (∀ a, (∃ b, residual b a) → ∃ b, keep b ∧ residual b a) := by
  have exactProjection :=
    (Research.contextIffProjection (fun a b => residual b a)
      (fun a => ∃ b, keep b ∧ residual b a))
  constructor
  · intro pruning
    apply fun a => ((exactProjection.mp ?_) a).mp
    intro outside
    constructor
    · intro h
      obtain ⟨a, b, use, he, ho⟩ := (pruning outside).mp h
      exact ⟨a, ⟨b, use, he⟩, ho⟩
    · rintro ⟨a, ⟨b, use, he⟩, ho⟩
      exact (pruning outside).mpr ⟨a, b, use, he, ho⟩
  · intro cover outside
    constructor
    · rintro ⟨a, b, he, ho⟩
      obtain ⟨c, use, hc⟩ := cover a ⟨b, he⟩
      exact ⟨a, c, use, hc, ho⟩
    · rintro ⟨a, b, _, he, ho⟩
      exact ⟨a, b, he, ho⟩

/-- Every element reaches a maximal one when strict inclusion raises a
    bounded rank. For a finite family, count the branches it dominates. -/
theorem coveredByMaximal {B A : Type} (residual : B → A → Prop)
    (rank : B → Nat) (bound : Nat) (bounded : ∀ p, rank p ≤ bound)
    (increase : ∀ p q, Dominates residual p q → ¬ Dominates residual q p → rank p < rank q) :
    Covers residual (Maximal residual) := by
  classical
  suffices aux : ∀ n : Nat, ∀ p : B, bound - rank p = n →
      ∃ q, Maximal residual q ∧ Dominates residual p q by
    intro p
    exact aux (bound - rank p) p rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p atRank
    by_cases maximal : Maximal residual p
    · exact ⟨p, maximal, fun _ h => h⟩
    · have next : ∃ q, Dominates residual p q ∧ ¬ Dominates residual q p := by
        by_cases found : ∃ q, Dominates residual p q ∧ ¬ Dominates residual q p
        · exact found
        · exfalso
          apply maximal
          intro q dom
          by_cases reverse : Dominates residual q p
          · exact reverse
          · exact False.elim (found ⟨q, dom, reverse⟩)
      obtain ⟨q, dom, strict⟩ := next
      have higher := increase p q dom strict
      have hBound := bounded q
      have smaller : bound - rank q < n := by omega
      obtain ⟨r, hmax, qr⟩ := ih (bound - rank q) smaller q rfl
      exact ⟨r, hmax, dominatesTrans dom qr⟩

/-- A cover based on individual dominance must retain a member of every
    maximal equivalence class. -/
theorem maximalClassNeeded {B A : Type} (residual : B → A → Prop)
    (keep : B → Prop) (cover : Covers residual keep) (b : B)
    (maximal : Maximal residual b) :
    ∃ c, keep c ∧ Dominates residual b c ∧ Dominates residual c b := by
  obtain ⟨c, retained, above⟩ := cover b
  exact ⟨c, retained, above, maximal c above⟩

/-- Vacuous dominance aside, distinct branches with disjoint sets of exterior
    completions cannot dominate one another. -/
theorem noDominanceAcrossDisjoint {B A : Type} (residual : B → A → Prop)
    (unique : ∀ a b c, residual b a → residual c a → b = c)
    (b c : B) (possible : ∃ a, residual b a) :
    Dominates residual b c ↔ b = c := by
  constructor
  · intro dom
    obtain ⟨a, valid⟩ := possible
    exact unique a b c valid (dom a valid)
  · rintro rfl a h
    exact h

def MatchesCopies {I O G : Type} (groupIn : I → G) (groupOut : O → G)
    (inside : I → Bool) (outside : O → Bool) : Prop :=
  ∀ i o, groupIn i = groupOut o → inside i = outside o

/-- If every equality group touched by a block also has an outside copy, each
    outside assignment determines every inside bit. -/
theorem copiesDetermineInside {I O G : Type} (groupIn : I → G) (groupOut : O → G)
    (outsideCopy : ∀ i, ∃ o, groupIn i = groupOut o)
    (insideFirst insideSecond : I → Bool) (outside : O → Bool)
    (first : MatchesCopies groupIn groupOut insideFirst outside)
    (second : MatchesCopies groupIn groupOut insideSecond outside) :
    insideFirst = insideSecond := by
  funext i
  obtain ⟨o, matchGroup⟩ := outsideCopy i
  exact (first i o matchGroup).trans (second i o matchGroup).symm

/-- All assignments are covered by clause-falsifying cubes exactly when the
    conjunction is unsatisfiable. For 3-CNF each cube has at most three tests. -/
theorem falsifyingCubesCoverIffUnsat {A C : Type} (clauses : C → A → Prop) :
    (∀ a, ∃ c, ¬ clauses c a) ↔ ¬ ∃ a, ∀ c, clauses c a := by
  classical
  constructor
  · rintro cover ⟨a, model⟩
    obtain ⟨c, fails⟩ := cover a
    exact fails (model c)
  · intro unsat a
    by_cases found : ∃ c, ¬ clauses c a
    · exact found
    · exfalso
      apply unsat
      refine ⟨a, ?_⟩
      intro c
      by_cases valid : clauses c a
      · exact valid
      · exact False.elim (found ⟨c, valid⟩)

theorem collectiveCoverKeepsEveryFeasible {B A : Type} (residual : B → A → Prop)
    (keep : B → Prop)
    (disjoint : ∀ a b c, residual b a → residual c a → b = c)
    (covered : ∀ a, (∃ b, residual b a) → ∃ b, keep b ∧ residual b a)
    (b : B) (possible : ∃ a, residual b a) : keep b := by
  obtain ⟨a, ha⟩ := possible
  obtain ⟨c, retained, hc⟩ := covered a ⟨b, ha⟩
  rw [disjoint a b c ha hc]
  exact retained

/-- A failed collective cover has one falsified clause from every retained case.
    With a fixed number of retained 2-CNFs, enumerate those clause choices and
    test the resulting assignments of signed unit literals. -/
theorem collectiveCounterexampleIff {A B C : Type} (source : A → Prop)
    (keep : B → Prop) (clause : B → C → A → Prop) :
    (¬ ∀ a, source a → ∃ b, keep b ∧ ∀ c, clause b c a) ↔
    (∃ a, source a ∧ ∀ b, keep b → ∃ c, ¬ clause b c a) := by
  classical
  constructor
  · intro failure
    by_cases found : ∃ a, source a ∧ ∀ b, keep b → ∃ c, ¬ clause b c a
    · exact found
    · exfalso
      apply failure
      intro a ha
      by_cases passes : ∃ b, keep b ∧ ∀ c, clause b c a
      · exact passes
      · exfalso
        apply found
        refine ⟨a, ha, ?_⟩
        intro b hb
        by_cases bad : ∃ c, ¬ clause b c a
        · exact bad
        · exfalso
          apply passes
          refine ⟨b, hb, ?_⟩
          intro c
          by_cases works : clause b c a
          · exact works
          · exact False.elim (bad ⟨c, works⟩)
  · rintro ⟨a, ha, failure⟩ all
    obtain ⟨b, hb, every⟩ := all a ha
    obtain ⟨c, fails⟩ := failure b hb
    exact fails (every c)
end BlockRepresentatives

#print axioms BlockRepresentatives.satisfiableIffRepresentatives
#print axioms BlockRepresentatives.allContextsIffCollectiveCover
#print axioms BlockRepresentatives.coveredByMaximal
#print axioms BlockRepresentatives.maximalClassNeeded
#print axioms BlockRepresentatives.noDominanceAcrossDisjoint
#print axioms BlockRepresentatives.copiesDetermineInside
#print axioms BlockRepresentatives.falsifyingCubesCoverIffUnsat

#print axioms BlockRepresentatives.collectiveCoverKeepsEveryFeasible
#print axioms BlockRepresentatives.collectiveCounterexampleIff
