import Std

/-! Reproduce with Lean 4.19.0: lean FlipNormalization.lean -/

namespace FlipNormalization

abbrev Assignment (V : Type) := V → Bool

def xor {V : Type} (a b : Assignment V) : Assignment V := fun v => a v ^^ b v

def Stabilizes {V : Type} (models : Assignment V → Prop) (mask : Assignment V) : Prop :=
  ∀ a, models a ↔ models (xor a mask)

theorem zeroStabilizes {V : Type} (models : Assignment V → Prop) :
    Stabilizes models (fun _ => false) := by
  intro a
  have same : xor a (fun _ => false) = a := by funext v; simp [xor]
  rw [same]

theorem stabilizersClosed {V : Type} {models : Assignment V → Prop}
    {m n : Assignment V} (hm : Stabilizes models m) (hn : Stabilizes models n) :
    Stabilizes models (xor m n) := by
  intro a
  have same : xor (xor a m) n = xor a (xor m n) := by
    funext v
    exact Bool.xor_assoc (a v) (m v) (n v)
  exact (hm a).trans (same ▸ hn (xor a m))

def FromScopes {V S : Type} {Local : S → Type} (index : ∀ s, Local s → V)
    (localModels : ∀ s, Assignment (Local s) → Prop) (a : Assignment V) : Prop :=
  ∀ s, localModels s (fun p => a (index s p))

/-- A translation certified on every clause scope stabilizes their conjunction. -/
theorem scopesStabilize {V S : Type} {Local : S → Type} (index : ∀ s, Local s → V)
    (localModels : ∀ s, Assignment (Local s) → Prop) (mask : Assignment V)
    (each : ∀ s, Stabilizes (localModels s) (fun i => mask (index s i))) :
    Stabilizes (FromScopes index localModels) mask := by
  intro a
  constructor
  · intro satisfied s
    exact (each s _).mp (satisfied s)
  · intro satisfied s
    exact (each s _).mpr (satisfied s)

def clearOne {V J : Type} (pivot : J → V) (masks : J → Assignment V)
    (j : J) (a : Assignment V) : Assignment V :=
  if a (pivot j) then xor a (masks j) else a

def normalize {V J : Type} (pivot : J → V) (masks : J → Assignment V) :
    List J → Assignment V → Assignment V
  | [], a => a
  | j :: tail, a => normalize pivot masks tail (clearOne pivot masks j a)

theorem normalizePreserves {V J : Type} {models : Assignment V → Prop}
    (pivot : J → V) (masks : J → Assignment V)
    (valid : ∀ j, Stabilizes models (masks j)) (js : List J) (a : Assignment V) :
    models a ↔ models (normalize pivot masks js a) := by
  induction js generalizing a with
  | nil => rfl
  | cons j tail ih =>
    change models a ↔ models (normalize pivot masks tail (clearOne pivot masks j a))
    have one : models a ↔ models (clearOne pivot masks j a) := by
      cases h : a (pivot j) with
      | false => simp [clearOne, h]
      | true => simpa [clearOne, h] using valid j a
    exact one.trans (ih (clearOne pivot masks j a))

theorem clearOneAtPivot {V J : Type} [DecidableEq J] (pivot : J → V)
    (masks : J → Assignment V)
    (separate : ∀ j k, masks j (pivot k) = (if j = k then true else false))
    (j k : J) (a : Assignment V) :
    clearOne pivot masks j a (pivot k) = if j = k then false else a (pivot k) := by
  by_cases equal : j = k
  · subst k
    cases h : a (pivot j) <;> simp [clearOne, xor, h, separate]
  · cases h : a (pivot j) <;> simp [clearOne, xor, h, separate, equal]

theorem normalizeAtPivot {V J : Type} [DecidableEq J] (pivot : J → V)
    (masks : J → Assignment V)
    (separate : ∀ j k, masks j (pivot k) = (if j = k then true else false))
    (js : List J) (k : J) (a : Assignment V) :
    normalize pivot masks js a (pivot k) = if k ∈ js then false else a (pivot k) := by
  induction js generalizing a with
  | nil => simp [normalize]
  | cons j tail ih =>
    change normalize pivot masks tail (clearOne pivot masks j a) (pivot k) =
      if k ∈ j :: tail then false else a (pivot k)
    rw [ih, clearOneAtPivot pivot masks separate]
    by_cases rest : k ∈ tail
    · simp [rest]
    · by_cases equal : j = k
      · subst j
        simp [rest]
      · have different : k ≠ j := fun h => equal h.symm
        simp [rest, equal, different]

/-- One representative survives in every satisfiable orbit of the supplied masks. -/
theorem canFixPivots {V J : Type} [DecidableEq J] (models : Assignment V → Prop)
    (pivot : J → V) (masks : J → Assignment V)
    (valid : ∀ j, Stabilizes models (masks j))
    (separate : ∀ j k, masks j (pivot k) = (if j = k then true else false))
    (js : List J) (covers : ∀ j, j ∈ js) :
    (∃ a, models a) ↔ ∃ a, models a ∧ ∀ j, a (pivot j) = false := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨normalize pivot masks js a, (normalizePreserves pivot masks valid js a).mp ha, ?_⟩
    intro j
    simpa [covers j] using normalizeAtPivot pivot masks separate js j a
  · rintro ⟨a, ha, _⟩
    exact ⟨a, ha⟩

/-- A single non-tautological clause on its scope leaves a unique forbidden
    local assignment. Its only translation symmetry is the zero mask. -/
theorem singleForbiddenStabilizer {V : Type} (bad mask : Assignment V)
    (stable : Stabilizes (fun a => a ≠ bad) mask) : ∀ v, mask v = false := by
  have same : xor bad mask = bad := by
    classical
    by_cases equal : xor bad mask = bad
    · exact equal
    · exact False.elim ((stable bad).mpr equal rfl)
  intro v
  have bit := congrFun same v
  change (bad v ^^ mask v) = bad v at bit
  cases first : bad v <;> cases second : mask v <;> simp_all

def Implies (a b : Bool) : Prop := a = true → b = true

def ChainTo (destination : Bool) : Bool → List Bool → Prop
  | current, [] => Implies current destination
  | current, next :: rest => Implies current next ∧ ChainTo destination next rest

theorem chainPropagates (destination current : Bool) (rest : List Bool)
    (chain : ChainTo destination current rest) (start : current = true) :
    destination = true ∧ ∀ b ∈ rest, b = true := by
  induction rest generalizing current with
  | nil => exact ⟨chain start, by simp⟩
  | cons next rest ih =>
    have nextTrue := chain.1 start
    obtain ⟨finish, tail⟩ := ih next chain.2 nextTrue
    refine ⟨finish, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with equal | more
    · exact equal ▸ nextTrue
    · exact tail b more

theorem anyTrueReachesEnd (destination current : Bool) (rest : List Bool)
    (chain : ChainTo destination current rest) (some : true ∈ rest) : destination = true := by
  induction rest generalizing current with
  | nil => simp at some
  | cons next rest ih =>
    rcases List.mem_cons.mp some with equal | more
    · exact (chainPropagates destination next rest chain.2 equal.symm).1
    · exact ih next chain.2 more

/-- Directed binary implications around a cycle force all copies equal. -/
theorem implicationCycleIdentifies (first : Bool) (rest : List Bool)
    (cycle : ChainTo first first rest) : ∀ b ∈ rest, b = first := by
  intro b hb
  cases first
  · cases b
    · rfl
    · exact False.elim (Bool.false_ne_true (anyTrueReachesEnd false false rest cycle hb))
  · exact (chainPropagates true true rest cycle rfl).2 b hb

/-- Checking a proposed semantic flip can test unsatisfiability even when a
    separate, always-satisfiable branch is present. -/
theorem singleSemanticFlipIffUnsat {A : Type} (original : A → Prop) :
    (∀ (a : A) (w z : Bool),
      (w = true ∨ (original a ∧ z = false)) ↔
      (w = true ∨ (original a ∧ (!z) = false))) ↔ ¬ ∃ a, original a := by
  constructor
  · rintro good ⟨a, ha⟩
    have impossible := (good a false false).mp (Or.inr ⟨ha, rfl⟩)
    simp at impossible
  · intro unsat a w z
    have no : ¬ original a := fun h => unsat ⟨a, h⟩
    simp [no]

def combineMasks {V J : Type} (masks : J → Assignment V) : List J → Assignment V
  | [] => fun _ => false
  | j :: rest => xor (masks j) (combineMasks masks rest)

theorem maskSumAtPivot {V J : Type} [DecidableEq J] (pivot : J → V)
    (masks : J → Assignment V)
    (separate : ∀ j k, masks j (pivot k) = (if j = k then true else false))
    (chosen : List J) (distinct : chosen.Nodup) (k : J) :
    combineMasks masks chosen (pivot k) = decide (k ∈ chosen) := by
  induction chosen with
  | nil => simp [combineMasks]
  | cons j tail ih =>
    have parts := List.nodup_cons.mp distinct
    change (masks j (pivot k) ^^ combineMasks masks tail (pivot k)) = decide (k ∈ j :: tail)
    rw [separate, ih parts.2]
    by_cases equal : j = k
    · subst k
      simp [parts.1]
    · have reverse : k ≠ j := fun he => equal he.symm
      simp [equal, reverse]

/-- Two zero-pivot assignments in the same basis orbit must be identical. -/
theorem zeroPivotRepresentativeUnique {V J : Type} [DecidableEq J] (pivot : J → V)
    (masks : J → Assignment V)
    (separate : ∀ j k, masks j (pivot k) = (if j = k then true else false))
    (chosen : List J) (distinct : chosen.Nodup) (a b : Assignment V)
    (aZero : ∀ j, a (pivot j) = false) (bZero : ∀ j, b (pivot j) = false)
    (orbit : b = xor a (combineMasks masks chosen)) : b = a := by
  cases chosen with
  | nil =>
    have empty : xor a (combineMasks masks []) = a := by
      funext i
      simp [xor, combineMasks]
    exact orbit.trans empty
  | cons j tail =>
    have bit := congrFun orbit (pivot j)
    have set : combineMasks masks (j :: tail) (pivot j) = true := by
      simpa using maskSumAtPivot pivot masks separate (j :: tail) distinct j
    simp [xor, aZero j, bZero j, set] at bit
end FlipNormalization

#print axioms FlipNormalization.stabilizersClosed
#print axioms FlipNormalization.scopesStabilize
#print axioms FlipNormalization.canFixPivots
#print axioms FlipNormalization.singleForbiddenStabilizer
#print axioms FlipNormalization.implicationCycleIdentifies
#print axioms FlipNormalization.singleSemanticFlipIffUnsat

#print axioms FlipNormalization.zeroPivotRepresentativeUnique
