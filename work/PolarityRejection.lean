import PolarityProjectionSearch

/-! A failed projection can carry only the boundary literals used in its derivation. -/

namespace PolarityProjection

open Finset

variable {I : Type} [DecidableEq I]

abbrev Cube (I : Type) := Finset (I × Bool)

def Matches (c : Cube I) (x : I → Bool) : Prop :=
  ∀ p ∈ c, x p.1 = p.2

def Rejects (f : NNF I) (c : Cube I) : Prop :=
  ∀ x, Matches c x → f.eval x = false

def context (fixed : Finset I) (env : I → Bool) : Cube I :=
  fixed.image fun i => (i, env i)

theorem matches_context (fixed : Finset I) (env x : I → Bool) :
    Matches (context fixed env) x ↔ Agree fixed x env := by
  constructor
  · intro holds i hi
    exact holds _ (mem_image.mpr ⟨i, hi, rfl⟩)
  · intro holds p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact holds i hi

omit [DecidableEq I] in
theorem matches_of_subset {c d : Cube I} {x : I → Bool}
    (h : c ⊆ d) (fits : Matches d x) : Matches c x :=
  fun p hp => fits p (h hp)

def resolved (v : I) (zero one : Cube I) : Cube I :=
  (zero.erase (v, false)) ∪ (one.erase (v, true))

inductive Refutes : NNF I → Cube I → Prop
  | zero : Refutes (.const false) ∅
  | literal (v : I) (p : Bool) : Refutes (.lit v p) {(v, !p)}
  | andLeft {l r : NNF I} {c : Cube I} :
    Refutes l c → Refutes (.and l r) c
  | andRight {l r : NNF I} {c : Cube I} :
    Refutes r c → Refutes (.and l r) c
  | orBoth {l r : NNF I} {a b : Cube I} :
    Refutes l a → Refutes r b → Refutes (.or l r) (a ∪ b)
  | branch {f : NNF I} {a b : Cube I} (v : I) :
    Refutes f a → Refutes f b → Refutes f (resolved v a b)

theorem Refutes.sound {f : NNF I} {c : Cube I} (proof : Refutes f c) : Rejects f c := by
  induction proof with
  | zero =>
    intro x _
    rfl
  | literal v p =>
    intro x fits
    have bit := fits (v, !p) (mem_singleton_self _)
    change x v = !p at bit
    change (x v == p) = false
    rw [bit]
    cases p <;> rfl
  | andLeft child ih =>
    intro x fits
    simp [NNF.eval, ih x fits]
  | andRight child ih =>
    intro x fits
    simp [NNF.eval, ih x fits]
  | orBoth childL childR ihl ihr =>
    intro x fits
    simp [NNF.eval, ihl x (matches_of_subset subset_union_left fits),
      ihr x (matches_of_subset subset_union_right fits)]
  | @branch f a b v zeroProof oneProof ihz iho =>
    intro x fits
    cases chosen : x v
    · apply ihz x
      intro p hp
      by_cases pivot : p = (v, false)
      · simpa only [pivot] using chosen
      · exact fits p (mem_union_left _ (mem_erase.mpr ⟨pivot, hp⟩))
    · apply iho x
      intro p hp
      by_cases pivot : p = (v, true)
      · simpa only [pivot] using chosen
      · exact fits p (mem_union_right _ (mem_erase.mpr ⟨pivot, hp⟩))

theorem refutes_reuse {f : NNF I} {c : Cube I} (proof : Refutes f c)
    {fixed : Finset I} {env : I → Bool} (fits : c ⊆ context fixed env) :
    ¬ Extends f fixed env := by
  rintro ⟨x, agrees, holds⟩
  have bad := proof.sound x (matches_of_subset fits ((matches_context fixed env x).mpr agrees))
  rw [holds] at bad
  contradiction

def setBit (env : I → Bool) (i : I) (bit : Bool) : I → Bool :=
  fun v => if v = i then bit else env v

theorem erase_branch_fits (v : I) (bit : Bool) (fixed : Finset I) (env : I → Bool)
    (c : Cube I) (covered : c ⊆ context (insert v fixed) (setBit env v bit)) :
    c.erase (v, bit) ⊆ context fixed env := by
  intro entry he
  obtain ⟨different, inCube⟩ := mem_erase.mp he
  obtain ⟨j, hj, rfl⟩ := mem_image.mp (covered inCube)
  have noPivot : j ≠ v := by
    intro eq
    subst j
    exact different (by simp [setBit])
  exact mem_image.mpr ⟨j, (mem_insert.mp hj).resolve_left noPivot, by simp [setBit, noPivot]⟩

theorem skip_unused_pivot {f : NNF I} {c : Cube I} (proof : Refutes f c)
    (v : I) (bit : Bool) (fixed : Finset I) (env : I → Bool)
    (covered : c ⊆ context (insert v fixed) (setBit env v bit)) (unused : (v, bit) ∉ c) :
    ¬ Extends f fixed env := by
  have parent := erase_branch_fits v bit fixed env c covered
  rw [erase_eq_of_notMem unused] at parent
  exact refutes_reuse proof parent

private theorem cube_split_bound (v : I) (fixed : Finset I) (env : I → Bool)
    (a b : Cube I) (zero : a ⊆ context (insert v fixed) (setBit env v false))
    (one : b ⊆ context (insert v fixed) (setBit env v true)) :
    resolved v a b ⊆ context fixed env :=
  union_subset (erase_branch_fits v false fixed env a zero) (erase_branch_fits v true fixed env b one)

theorem discharge (f : NNF I) (fixed fresh : Finset I) (env : I → Bool)
    (outside : Disjoint fixed fresh)
    (leaves : ∀ x, Agree fixed x env →
      ∃ c ⊆ context (fixed ∪ fresh) x, Refutes f c) :
    ∃ c ⊆ context fixed env, Refutes f c := by
  induction fresh using Finset.induction_on generalizing fixed env with
  | empty =>
    simpa only [union_empty] using leaves env (fun _ _ => rfl)
  | @insert v remaining absent ih =>
    have notFixed : v ∉ fixed := fun hv => disjoint_left.mp outside hv (mem_insert_self _ _)
    have nextDisjoint : Disjoint (insert v fixed) remaining := by
      refine disjoint_left.mpr fun j hj hr => ?_
      rcases mem_insert.mp hj with rfl | old
      · exact absent hr
      · exact disjoint_left.mp outside old (mem_insert_of_mem hr)
    have rewriteUnion : (insert v fixed) ∪ remaining = fixed ∪ insert v remaining := by
      ext j
      simp only [mem_union, mem_insert]
      tauto
    have branch (bit : Bool) : ∃ c ⊆ context (insert v fixed) (setBit env v bit), Refutes f c := by
      apply ih (insert v fixed) (setBit env v bit) nextDisjoint
      intro x agrees
      rw [rewriteUnion]
      apply leaves x
      intro j hj
      have different : j ≠ v := fun eq => notFixed (eq ▸ hj)
      simpa [setBit, different] using agrees j (mem_insert_of_mem hj)
    obtain ⟨a, az, ha⟩ := branch false
    obtain ⟨b, bo, hb⟩ := branch true
    exact ⟨resolved v a b, cube_split_bound v fixed env a b az bo, Refutes.branch v ha hb⟩

theorem refutes_complete (f : NNF I) (fixed : Finset I) (env : I → Bool)
    (bad : ¬ Extends f fixed env) : ∃ c ⊆ context fixed env, Refutes f c := by
  classical
  induction f generalizing fixed env with
  | const b =>
    cases b
    · exact ⟨∅, empty_subset _, Refutes.zero⟩
    · exact (bad ⟨env, fun _ _ => rfl, rfl⟩).elim
  | lit v p =>
    have seen : v ∈ fixed := by
      by_contra unfixed
      apply bad
      refine ⟨setBit env v p, ?_, ?_⟩
      · intro j hj
        have diff : j ≠ v := fun eq => unfixed (eq ▸ hj)
        simp [setBit, diff]
      · simp [NNF.eval, setBit]
    have unequal : env v ≠ p := fun eq =>
      bad ⟨env, fun _ _ => rfl, beq_iff_eq.mpr eq⟩
    have oppositeBit : env v = !p := by cases h : env v <;> cases p <;> simp_all
    refine ⟨{(v, !p)}, singleton_subset_iff.mpr ?_, Refutes.literal v p⟩
    exact mem_image.mpr ⟨v, seen, by simp [oppositeBit]⟩
  | or l r ihl ihr =>
    rw [extends_or] at bad
    obtain ⟨a, aFits, aBad⟩ := ihl fixed env (fun h => bad (Or.inl h))
    obtain ⟨b, bFits, bBad⟩ := ihr fixed env (fun h => bad (Or.inr h))
    exact ⟨a ∪ b, union_subset aFits bFits, Refutes.orBoth aBad bBad⟩
  | and l r ihl ihr =>
    let fresh := freshClashes l r fixed
    have sep : Disjoint fixed fresh :=
      disjoint_left.mpr fun _ present freshMem => (mem_sdiff.mp freshMem).2 present
    have boundary : fixed ∪ fresh = fixed ∪ clashes l r := by
      ext j
      simp [fresh, freshClashes]
    apply discharge (.and l r) fixed fresh env sep
    intro a agrees
    rw [boundary]
    by_cases left : Extends l (fixed ∪ clashes l r) a
    · have notRight : ¬ Extends r (fixed ∪ clashes l r) a :=
        fun right => bad ((extends_and l r fixed env).mpr ⟨a, agrees, left, right⟩)
      obtain ⟨c, fits, proof⟩ := ihr _ _ notRight
      exact ⟨c, fits, Refutes.andRight proof⟩
    · obtain ⟨c, fits, proof⟩ := ihl _ _ left
      exact ⟨c, fits, Refutes.andLeft proof⟩

theorem solve_false_iff_reusable (f : NNF I) (fixed : Finset I) (env : I → Bool) :
    solve f fixed env = false ↔ ∃ c ⊆ context fixed env, Refutes f c := by
  rw [← Bool.not_eq_true, solve_exact]
  exact ⟨refutes_complete f fixed env, fun ⟨_, fits, proof⟩ => refutes_reuse proof fits⟩

end PolarityProjection

#print axioms PolarityProjection.Refutes.sound
#print axioms PolarityProjection.refutes_reuse
#print axioms PolarityProjection.skip_unused_pivot
#print axioms PolarityProjection.solve_false_iff_reusable
