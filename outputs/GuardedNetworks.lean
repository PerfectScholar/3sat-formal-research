import GuardedAffineResearch

/-!
Reproduce with Lean 4.19.0 from the directory containing both source files:
  lean -o GuardedAffineResearch.olean GuardedAffineResearch.lean
  Set LEAN_PATH to that directory, then run: lean GuardedNetworks.lean
-/

namespace GuardedNetworks

inductive Network where
  | edge (active : Bool)
  | series (left right : Network)
  | parallel (left right : Network)

/-- An active subnetwork forces its terminals to carry the same value. -/
def Forces (active left right : Bool) : Prop :=
  active = true → left = right

def Network.Allows : Network → Bool → Bool → Prop
  | .edge active, left, right => Forces active left right
  | .series first second, left, right =>
      ∃ middle, first.Allows left middle ∧ second.Allows middle right
  | .parallel first second, left, right =>
      first.Allows left right ∧ second.Allows left right

def Network.conducts : Network → Bool
  | .edge active => active
  | .series first second => first.conducts && second.conducts
  | .parallel first second => first.conducts || second.conducts

theorem seriesProjection (g h left right : Bool) :
    (∃ middle, Forces g left middle ∧ Forces h middle right) ↔
      Forces (g && h) left right := by
  constructor
  · rintro ⟨middle, first, second⟩ both
    obtain ⟨hg, hh⟩ := Bool.and_eq_true_iff.mp both
    exact (first hg).trans (second hh)
  · intro force
    cases g
    · exact ⟨right, by simp [Forces], fun _ => rfl⟩
    · exact ⟨left, fun _ => rfl, by simpa [Forces] using force⟩

theorem parallelProjection (g h left right : Bool) :
    (Forces g left right ∧ Forces h left right) ↔
      Forces (g || h) left right := by
  constructor
  · rintro ⟨first, second⟩ either
    exact (Bool.or_eq_true_iff.mp either).elim first second
  · intro force
    exact ⟨fun hg => force (Bool.or_eq_true_iff.mpr (.inl hg)),
      fun hh => force (Bool.or_eq_true_iff.mpr (.inr hh))⟩

/-- Exact elimination of internal terminal values, at any depth. -/
theorem networkProjection (n : Network) (left right : Bool) :
    n.Allows left right ↔ Forces n.conducts left right := by
  induction n generalizing left right with
  | edge active => rfl
  | series first second ihFirst ihSecond =>
    change (∃ middle, first.Allows left middle ∧ second.Allows middle right) ↔
      Forces (first.conducts && second.conducts) left right
    simp only [ihFirst, ihSecond]
    exact seriesProjection first.conducts second.conducts left right
  | parallel first second ihFirst ihSecond =>
    change (first.Allows left right ∧ second.Allows left right) ↔
      Forces (first.conducts || second.conducts) left right
    rw [ihFirst, ihSecond, parallelProjection]

def clausePath (a b c : Bool) : Network :=
  .series (.edge (!a)) (.series (.edge (!b)) (.edge (!c)))

theorem clausePathCorrect (a b c : Bool) :
    (clausePath a b c).Allows false true ↔ a = true ∨ b = true ∨ c = true := by
  rw [networkProjection]
  cases a <;> cases b <;> cases c <;> simp [Forces, clausePath, Network.conducts]

abbrev ClauseValues := Bool × Bool × Bool

def ClauseHolds (c : ClauseValues) : Prop :=
  c.1 = true ∨ c.2.1 = true ∨ c.2.2 = true

def formulaNetwork : List ClauseValues → Network
  | [] => .edge false
  | c :: rest => .parallel (clausePath c.1 c.2.1 c.2.2) (formulaNetwork rest)

/-- Under every assignment of the original literals, parallel clause paths
    with opposite terminals project exactly to the original CNF. -/
theorem formulaNetworkCorrect (cs : List ClauseValues) :
    (formulaNetwork cs).Allows false true ↔ ∀ c ∈ cs, ClauseHolds c := by
  induction cs with
  | nil => simp [formulaNetwork, Network.Allows, Forces]
  | cons c cs ih =>
    change ((clausePath c.1 c.2.1 c.2.2).Allows false true ∧
      (formulaNetwork cs).Allows false true) ↔ _
    rw [clausePathCorrect, ih]
    simp [ClauseHolds]

abbrev Switches (n : Nat) := Fin n → Bool → Bool

def stack : (n : Nat) → Switches n → Network
  | 0, _ => .edge true
  | n + 1, a => .series (.parallel (.edge (a 0 false)) (.edge (a 0 true)))
      (stack n (fun i => a i.succ))

theorem stackConducts (n : Nat) (a : Switches n) :
    (stack n a).conducts = true ↔ ∀ i, a i false = true ∨ a i true = true := by
  induction n with
  | zero =>
    simp [stack, Network.conducts]
    exact fun i => Fin.elim0 i
  | succ n ih =>
    change ((a 0 false || a 0 true) && (stack n (fun i => a i.succ)).conducts) = true ↔ _
    rw [Bool.and_eq_true_iff, Bool.or_eq_true_iff, ih]
    constructor
    · intro h i
      exact Fin.cases h.1 (fun j => h.2 j) i
    · intro h
      exact ⟨h 0, fun i => h i.succ⟩

def Safe {n : Nat} (a : Switches n) : Prop :=
  ∃ i, a i false = false ∧ a i true = false

theorem stackProjection (n : Nat) (a : Switches n) :
    (stack n a).Allows false true ↔ Safe a := by
  rw [networkProjection]
  constructor
  · intro h
    by_cases safe : Safe a
    · exact safe
    · exfalso
      apply Bool.false_ne_true
      apply h
      apply (stackConducts n a).mpr
      intro i
      cases h0 : a i false <;> cases h1 : a i true
      · exact False.elim (safe ⟨i, h0, h1⟩)
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
  · rintro ⟨i, h0, h1⟩ h
    have either := (stackConducts n a).mp h i
    simp [h0, h1] at either

structure Literal (n : Nat) where
  stage : Fin n
  wire : Bool
  sign : Bool

def Falsifies {n : Nat} (a : Switches n) (c : List (Literal n)) : Prop :=
  ∀ l ∈ c, a l.stage l.wire ≠ l.sign

def meet {n : Nat} (a b : Switches n) : Switches n :=
  fun i wire => a i wire && b i wire

def pathPattern {n : Nat} (which : BitVec n) : Switches n :=
  fun i wire => which.getLsbD i.val == wire

theorem pathUnsafe {n : Nat} (which : BitVec n) : ¬ Safe (pathPattern which) := by
  rintro ⟨i, h0, h1⟩
  cases h : which.getLsbD i.val <;> simp_all [pathPattern]

theorem meetFalsifies {n : Nat} {a b : Switches n} {c : List (Literal n)}
    (hA : Falsifies a c) (hB : Falsifies b c) : Falsifies (meet a b) c := by
  intro l inClause
  have ha := hA l inClause
  have hb := hB l inClause
  cases h1 : a l.stage l.wire <;> cases h2 : b l.stage l.wire <;>
    cases hs : l.sign <;> simp_all [meet]

theorem distinctPathsSafeAtMeet {n : Nat} {u v : BitVec n} (h : u ≠ v) :
    Safe (meet (pathPattern u) (pathPattern v)) := by
  classical
  have distinct : ∃ i : Fin n, u.getLsbD i.val ≠ v.getLsbD i.val := by
    by_cases found : ∃ i : Fin n, u.getLsbD i.val ≠ v.getLsbD i.val
    · exact found
    · exfalso
      apply h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases eq : u.getLsbD i = v.getLsbD i
      · exact eq
      · exact False.elim (found ⟨⟨i, hi⟩, eq⟩)
  obtain ⟨i, hi⟩ := distinct
  refine ⟨i, ?_⟩
  cases hu : u.getLsbD i.val <;> cases hv : v.getLsbD i.val <;>
    simp_all [meet, pathPattern]

/-- Any exact CNF on the switches alone needs at least one clause per path. -/
theorem stackCNFLowerBound {n m : Nat} (clauses : Fin m → List (Literal n))
    (exactCNF : ∀ a : Switches n,
      (stack n a).Allows false true ↔ ∀ j, ¬ Falsifies a (clauses j)) :
    2 ^ n ≤ m := by
  classical
  apply Research.uniqueCoverageLowerBound
    (fun j i => Falsifies (pathPattern (⟨i⟩ : BitVec n)) (clauses j))
  · intro i
    by_cases found : ∃ j, Falsifies (pathPattern (⟨i⟩ : BitVec n)) (clauses j)
    · exact found
    · exfalso
      apply pathUnsafe (⟨i⟩ : BitVec n)
      apply (stackProjection n _).mp
      apply (exactCNF _).mpr
      exact fun j hj => found ⟨j, hj⟩
  · intro j x y hx hy
    by_cases eq : x = y
    · exact eq
    · exfalso
      have diff : (⟨x⟩ : BitVec n) ≠ ⟨y⟩ := fun he => eq (congrArg BitVec.toFin he)
      let witness : Switches n := meet (pathPattern (⟨x⟩ : BitVec n))
        (pathPattern (⟨y⟩ : BitVec n))
      have safe : Safe witness := distinctPathsSafeAtMeet diff
      have allows := (stackProjection n witness).mpr safe
      exact (exactCNF witness).mp allows j (meetFalsifies hx hy)

/-- Two assignments can be joined whenever they agree on the variables
    shared by the two scopes. -/
theorem glueAssignments {Index : Type} (leftScope rightScope : Index → Prop)
    (a b : Index → Bool)
    (agree : ∀ i, leftScope i → rightScope i → a i = b i) :
    ∃ joined : Index → Bool, (∀ i, leftScope i → joined i = a i) ∧
      (∀ i, rightScope i → joined i = b i) := by
  classical
  refine ⟨fun i => if leftScope i then a i else b i, ?_, ?_⟩
  · intro i hi
    simp [hi]
  · intro i hi
    by_cases hl : leftScope i
    · simpa [hl] using agree i hl hi
    · simp [hl]

/-- Even one common switch can make separately achievable outcomes incompatible. -/
theorem sharedSwitchMustAgree :
    (∃ g : Bool, (Network.edge g).Allows false true) ∧
    (∃ g : Bool, (Network.edge (!g)).Allows false true) ∧
    (¬ ∃ g : Bool, (Network.parallel (Network.edge g) (Network.edge (!g))).Allows false true) := by
  constructor
  · exact ⟨false, by simp [Network.Allows, Forces]⟩
  constructor
  · exact ⟨true, by simp [Network.Allows, Forces]⟩
  · rintro ⟨g, h⟩
    cases g <;> simp [Network.Allows, Forces] at h
end GuardedNetworks

#print axioms GuardedNetworks.networkProjection
#print axioms GuardedNetworks.formulaNetworkCorrect
#print axioms GuardedNetworks.stackCNFLowerBound
#print axioms GuardedNetworks.glueAssignments

#print axioms GuardedNetworks.sharedSwitchMustAgree
