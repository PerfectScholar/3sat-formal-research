import AffineSelectorNormalization

/-! Conjoin a collection of affine factors guarded by the same selector.
Each branch accumulates equations in one row system. Exact compaction can
be done after any prefix of the factors. -/

namespace AffineGuardGroup

open AffinePivotDefect AffineDecisionElimination AffineOverlapCompression Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]

abbrev Factor (V : Type) := Equations V × Equations V

def chosen (bit : F₂) (factor : Factor V) : Equations V :=
  if bit = 0 then factor.1 else factor.2

def Loads (sharedRows : Equations V) (factors : List (Factor V)) (selector : V)
    (x : Witness V) : Prop :=
  Holds sharedRows x ∧ ∀ factor ∈ factors, Holds (chosen (x selector) factor) x

def branch (sharedRows : Equations V) (factors : List (Factor V)) (selector : V)
    (bit : F₂) : Equations V :=
  (selector, bit) :: (sharedRows ++ factors.flatMap (chosen bit))

def binaryFactor (selectorValue : F₂) (other : V × F₂) : Factor V :=
  if selectorValue = 0 then ([], [other]) else ([other], [])

/-- Either test of a binary affine clause can serve as its selector. -/
theorem binaryFactor_exact (selector : V) (value : F₂) (other : V × F₂) (x : Witness V) :
    Holds (chosen (x selector) (binaryFactor value other)) x ↔
      x selector = value ∨ x other.1 = other.2 := by
  rcases bit_cases (x selector) with h | h <;>
    rcases bit_cases value with b | b <;> simp [chosen, binaryFactor, h, b]

private theorem holds_flatMap {I : Type} (factors : List I) (eqs : I → Equations V) (x : Witness V) :
    Holds (factors.flatMap eqs) x ↔ ∀ f ∈ factors, Holds (eqs f) x := by
  constructor
  · intro all factor present row member
    exact all row (List.mem_flatMap.mpr ⟨factor, present, member⟩)
  · intro all row member
    obtain ⟨factor, present, supported⟩ := List.mem_flatMap.mp member
    exact all factor present row supported

theorem holds_branch (sharedRows : Equations V) (factors : List (Factor V)) (selector : V)
    (bit : F₂) (x : Witness V) :
    Holds (branch sharedRows factors selector bit) x ↔
      x selector = bit ∧ Holds sharedRows x ∧ ∀ f ∈ factors, Holds (chosen bit f) x := by
  simp only [branch, holds_cons, holds_append, holds_flatMap]

theorem loads_iff_branches (sharedRows : Equations V) (factors : List (Factor V)) (selector : V)
    (x : Witness V) :
    Loads sharedRows factors selector x ↔
      Holds (branch sharedRows factors selector 0) x ∨ Holds (branch sharedRows factors selector 1) x := by
  simp only [holds_branch]
  constructor
  · intro loaded
    unfold Loads at loaded
    rcases bit_cases (x selector) with zero | one
    · exact Or.inl ⟨zero, by simpa only [zero] using loaded⟩
    · exact Or.inr ⟨one, by simpa only [one] using loaded⟩
  · unfold Loads
    rintro (⟨equal, good⟩ | ⟨equal, good⟩) <;> simpa only [equal] using good

omit [AddCommGroup V] [Module F₂ V] in
/-- Appending factors extends each branch by that branch's own equations.
    The two accumulated row systems suffice for every later merge with the same selector. -/
theorem branch_append (sharedRows : Equations V) (left right : List (Factor V))
    (selector : V) (bit : F₂) :
    branch sharedRows (left ++ right) selector bit =
      branch sharedRows left selector bit ++ right.flatMap (chosen bit) := by
  simp [branch, List.flatMap_append, List.append_assoc]

def equationScope (eqs : Equations V) : Submodule F₂ V :=
  Submodule.span F₂ {v | ∃ equation ∈ eqs, equation.1 = v}

theorem mem_equationScope (eqs : Equations V) {eq : V × F₂} (present : eq ∈ eqs) :
    eq.1 ∈ equationScope eqs :=
  Submodule.subset_span ⟨eq, present, rfl⟩

def systemFromWitness (eqs : Equations V) (center : Witness V) : RowSystem V :=
  ⟨equationScope eqs, (equationScope eqs).dualRestrict center⟩

theorem systemFromWitness_exact (eqs : Equations V) (center x : Witness V) (chosen : Holds eqs center) :
    (systemFromWitness eqs center).Accepts x ↔ Holds eqs x := by
  constructor
  · intro accepts eq present
    exact (accepts ⟨eq.1, mem_equationScope eqs present⟩).trans (chosen eq present)
  · intro holds
    have included : equationScope eqs ≤ LinearMap.ker (x - center) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨eq, present, rfl⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr ((holds eq present).trans (chosen eq present).symm))
    intro row
    have zero := LinearMap.mem_ker.mp (included row.property)
    change x row.val - center row.val = 0 at zero
    exact sub_eq_zero.mp zero

def groupScope (sharedRows : Equations V) (factors : List (Factor V)) (selector : V) :
    Submodule F₂ V :=
  equationScope (branch sharedRows factors selector 0) ⊔
    equationScope (branch sharedRows factors selector 1)

section Count

variable [FiniteDimensional F₂ V]

private theorem units_width (system : RowSystem V) (c : Equations V) (present : c ∈ units system) :
    c.length ≤ 2 := by
  obtain ⟨_, rfl⟩ := List.mem_ofFn.mp present
  simp

/-- When both branches admit assignments, their shared selector makes them
    disagree. Compiling the whole accumulated group then costs exactly its
    combined equation rank minus one clauses. -/
theorem compress_group_two_branches (sharedRows : Equations V) (factors : List (Factor V))
    (selector : V) (centerZero centerOne : Witness V)
    (zeroHolds : Holds (branch sharedRows factors selector 0) centerZero)
    (oneHolds : Holds (branch sharedRows factors selector 1) centerOne) :
    ∃ output : List (Equations V),
      output.length + 1 = finrank F₂ (groupScope sharedRows factors selector) ∧
      (∀ c ∈ output, c.length ≤ 2) ∧
      (∀ x, Admits output x ↔ Loads sharedRows factors selector x) ∧
      ∀ alternative : List (Equations V),
        (∀ x, Admits alternative x ↔ Loads sharedRows factors selector x) →
        output.length ≤ alternative.length := by
  let first := systemFromWitness (branch sharedRows factors selector 0) centerZero
  let second := systemFromWitness (branch sharedRows factors selector 1) centerOne
  let row : overlap first second := ⟨selector,
    mem_equationScope _ (by simp [branch] : (selector, (0 : F₂)) ∈ branch sharedRows factors selector 0),
    mem_equationScope _ (by simp [branch] : (selector, (1 : F₂)) ∈ branch sharedRows factors selector 1)⟩
  have incompatible : difference first second ≠ 0 := by
    intro trivial
    have atSelector := LinearMap.congr_fun trivial row
    change centerZero selector - centerOne selector = 0 at atSelector
    rw [(holds_branch _ _ _ _ _).mp zeroHolds |>.1,
      (holds_branch _ _ _ _ _).mp oneHolds |>.1] at atSelector
    exact (by decide : (0 : F₂) - 1 ≠ 0) atSelector
  obtain ⟨out, count, widths, exactOut, optimal⟩ :=
    AffineSelectorNormalization.conflicting_overlap_optimal first second incompatible
  have normalized (x : Witness V) :
      first.Accepts x ∨ second.Accepts x ↔ Loads sharedRows factors selector x := by
    rw [loads_iff_branches]
    exact or_congr (systemFromWitness_exact _ _ _ zeroHolds) (systemFromWitness_exact _ _ _ oneHolds)
  exact ⟨out, count, widths, fun x => (exactOut x).trans (normalized x),
    fun alternative equivalent => optimal alternative (fun x =>
      (equivalent x).trans (normalized x).symm)⟩

/-- At every prefix there is an exact group representation with at most one
    clause per independent equation row, at most two rows per clause.
    An impossible group is expressed by a single empty rejecting system. -/
theorem compress_group (sharedRows : Equations V) (factors : List (Factor V)) (selector : V) :
    ∃ output : List (Equations V),
      output.length ≤ max 1 (finrank F₂ (groupScope sharedRows factors selector)) ∧
      (∀ c ∈ output, c.length ≤ 2) ∧ ∀ x, Admits output x ↔ Loads sharedRows factors selector x := by
  classical
  let z := branch sharedRows factors selector 0
  let o := branch sharedRows factors selector 1
  by_cases cZero : ∃ x, Holds z x <;> by_cases cOne : ∃ x, Holds o x
  · obtain ⟨c0, h0⟩ := cZero
    obtain ⟨c1, h1⟩ := cOne
    obtain ⟨out, size, width, correct, _⟩ :=
      compress_group_two_branches sharedRows factors selector c0 c1 h0 h1
    exact ⟨out, le_trans (by omega) (le_max_right _ _), width, correct⟩
  · obtain ⟨center, holds⟩ := cZero
    let A := systemFromWitness z center
    have included : A.rows ≤ groupScope sharedRows factors selector := le_sup_left
    refine ⟨units A, ?_, units_width A, fun x => ?_⟩
    · rw [units_length]
      exact (Submodule.finrank_mono included).trans (le_max_right _ _)
    · rw [units_exact, systemFromWitness_exact z center x holds, loads_iff_branches]
      exact (or_iff_left fun h => cOne ⟨x, h⟩).symm
  · obtain ⟨center, holds⟩ := cOne
    let B := systemFromWitness o center
    have included : B.rows ≤ groupScope sharedRows factors selector := le_sup_right
    refine ⟨units B, ?_, units_width B, fun x => ?_⟩
    · rw [units_length]
      exact (Submodule.finrank_mono included).trans (le_max_right _ _)
    · rw [units_exact, systemFromWitness_exact o center x holds, loads_iff_branches]
      exact (or_iff_right fun h => cZero ⟨x, h⟩).symm
  · refine ⟨[[]], le_max_left _ _, by simp, fun x => ?_⟩
    rw [loads_iff_branches]
    have nonzero : ¬ Holds z x := fun h => cZero ⟨x, h⟩
    have nonone : ¬ Holds o x := fun h => cOne ⟨x, h⟩
    have rejects : ¬ Admits [[]] x := fun accept => accept [] (by simp) (holds_nil x)
    change Admits [[]] x ↔ Holds z x ∨ Holds o x
    simp [rejects, nonzero, nonone]

end Count

def fixRows (bit : F₂) (eqs : Equations (F₂ × V)) : Equations V :=
  eqs.map fun eq => (eq.1.2, eq.2 - eq.1.1 * bit)

theorem fixRows_exact (bit : F₂) (eqs : Equations (F₂ × V)) (x : Witness V) :
    Holds (fixRows bit eqs) x ↔ Holds eqs (lift bit x) := by
  unfold fixRows Holds
  simp only [List.forall_mem_map]
  refine forall_congr' fun row => imp_congr_right fun _ => ?_
  have atRow : lift bit x row.1 = row.1.1 * bit + x row.1.2 := by
    simp [lift, LinearMap.coprod_apply, mul_comm]
  rw [atRow, add_comm]
  exact eq_sub_iff_add_eq

/-- Eliminating the selector itself leaves the union of its two accumulated
    affine systems, after substituting the chosen bit in their rows. -/
theorem forget_group_selector (sharedRows : Equations (F₂ × V))
    (factors : List (Factor (F₂ × V))) (x : Witness V) :
    (∃ bit, Loads sharedRows factors pivot (lift bit x)) ↔
      Holds (fixRows 0 (branch sharedRows factors pivot 0)) x ∨
      Holds (fixRows 1 (branch sharedRows factors pivot 1)) x := by
  have reads (bit : F₂) : lift bit x pivot = bit := by
    simp [lift, pivot, LinearMap.coprod_apply]
  simp only [fixRows_exact]
  constructor
  · rintro ⟨bit, loads⟩
    have full := (holds_branch sharedRows factors pivot bit (lift bit x)).mpr
      ⟨reads bit, by simpa [Loads, reads] using loads⟩
    rcases bit_cases bit with zero | one
    · exact Or.inl (zero ▸ full)
    · exact Or.inr (one ▸ full)
  · rintro (zero | one)
    · exact ⟨0, (loads_iff_branches _ _ _ _).mpr (Or.inl zero)⟩
    · exact ⟨1, (loads_iff_branches _ _ _ _).mpr (Or.inr one)⟩

end AffineGuardGroup

#print axioms AffineGuardGroup.branch_append
#print axioms AffineGuardGroup.binaryFactor_exact
#print axioms AffineGuardGroup.compress_group
#print axioms AffineGuardGroup.compress_group_two_branches
#print axioms AffineGuardGroup.forget_group_selector
