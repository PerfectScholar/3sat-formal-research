import AffineBoundaryTree

/-! An exponential clause lower bound for exact projection onto the retained
    variables, even when each literal may read an arbitrary linear form. -/

namespace AffineProjectionBlowup

open AffinePivotDefect Module
open scoped BigOperators

abbrev PairBits := F₂ × F₂
abbrev Word (n : ℕ) := Fin n → PairBits
abbrev Row (n : ℕ) := Word n →ₗ[F₂] F₂
abbrev Clause (n : ℕ) := List (Row n × F₂)

def both : PairBits := (1, 1)

def Goal {n : ℕ} (x : Word n) : Prop := ∃ i, x i = both

def Holds {n : ℕ} (f : List (Clause n)) (x : Word n) : Prop :=
  ∀ c ∈ f, ∃ lit ∈ c, lit.1 x = lit.2

def Rejects {n : ℕ} (c : Clause n) (x : Word n) : Prop :=
  ∀ lit ∈ c, lit.1 x ≠ lit.2

instance {n : ℕ} (c : Clause n) (x : Word n) : Decidable (Rejects c x) := by
  unfold Rejects
  infer_instance

private theorem compatible_bit {a b c : F₂} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;> simp_all

theorem rejects_add_three {n : ℕ} (c : Clause n) {x y z : Word n}
    (hx : Rejects c x) (hy : Rejects c y) (hz : Rejects c z) : Rejects c (x + y + z) := by
  intro l hl
  have xbit := hx l hl
  have ybit := compatible_bit (hy l hl) xbit
  have zbit := compatible_bit (hz l hl) xbit
  rwa [map_add, map_add, ybit, zbit, AffineBatchProjection.add_self_zero, zero_add]

private def triangle : Finset PairBits := Finset.univ.erase both

private theorem triangle_card : triangle.card = 3 := by decide

private theorem projected_le_two {n : ℕ} (c : Clause n)
    (valid : ∀ x, Rejects c x → ¬Goal x) (i : Fin n) :
    (((Finset.univ.filter (Rejects c)).image (fun x => x i))).card ≤ 2 := by
  classical
  let projected := (Finset.univ.filter (Rejects c)).image (fun x => x i)
  change projected.card ≤ 2
  have inside : projected ⊆ triangle := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_erase.mpr ⟨fun eq => valid x (Finset.mem_filter.mp hx).2 ⟨i, eq⟩,
      Finset.mem_univ _⟩
  by_contra! big
  have eq := Finset.eq_of_subset_of_card_le inside (by rw [triangle_card]; omega)
  have h₀ : (0, 0) ∈ projected := by rw [eq]; decide
  have h₁ : (0, 1) ∈ projected := by rw [eq]; decide
  have h₂ : (1, 0) ∈ projected := by rw [eq]; decide
  obtain ⟨x, hx, xval⟩ := Finset.mem_image.mp h₀
  obtain ⟨y, hy, yval⟩ := Finset.mem_image.mp h₁
  obtain ⟨z, hz, zval⟩ := Finset.mem_image.mp h₂
  have rejects := rejects_add_three c (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    (Finset.mem_filter.mp hz).2
  apply valid _ rejects
  refine ⟨i, ?_⟩
  change x i + y i + z i = both
  rw [xval, yval, zval]
  decide

private theorem single_clause_bound {n : ℕ} (c : Clause n)
    (valid : ∀ x, Rejects c x → ¬Goal x) :
    (Finset.univ.filter (Rejects c)).card ≤ 2 ^ n := by
  classical
  let bad := Finset.univ.filter (Rejects c)
  let projected := fun i : Fin n => bad.image (fun x => x i)
  have included : bad ⊆ Fintype.piFinset projected := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    exact fun i => Finset.mem_image.mpr ⟨x, hx, rfl⟩
  calc
    bad.card ≤ (Fintype.piFinset projected).card := Finset.card_le_card included
    _ = ∏ i, (projected i).card := Fintype.card_piFinset _
    _ ≤ ∏ _ : Fin n, 2 := Finset.prod_le_prod (fun i _ => projected_le_two c valid i)
    _ = 2 ^ n := by simp

theorem clauses_times_cube_bound {n : ℕ} (f : List (Clause n))
    (equivalent : ∀ x : Word n, Holds f x ↔ Goal x) : 3 ^ n ≤ f.length * 2 ^ n := by
  classical
  let target := Fintype.piFinset (fun _ : Fin n => triangle)
  let clauseBad := fun c : Clause n => Finset.univ.filter (Rejects c)
  have targetSize : target.card = 3 ^ n := by simp [target, Fintype.card_piFinset, triangle_card]
  have covered : target ⊆ f.toFinset.biUnion clauseBad := by
    intro x hx
    have noGoal : ¬Goal x := by
      rintro ⟨i, yes⟩
      exact (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hx i)).1 yes
    have fails : ¬Holds f x := fun holds => noGoal ((equivalent x).mp holds)
    unfold Holds at fails
    push Not at fails
    obtain ⟨c, hc, rejects⟩ := fails
    exact Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr hc,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rejects⟩⟩
  have bound (c : Clause n) (hc : c ∈ f.toFinset) : (clauseBad c).card ≤ 2 ^ n := by
    apply single_clause_bound
    intro x rejects goal
    obtain ⟨lit, hl, hit⟩ := (equivalent x).mpr goal c (List.mem_toFinset.mp hc)
    exact rejects lit hl hit
  calc
    3 ^ n = target.card := targetSize.symm
    _ ≤ (f.toFinset.biUnion clauseBad).card := Finset.card_le_card covered
    _ ≤ ∑ c ∈ f.toFinset, (clauseBad c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ f.toFinset, 2 ^ n := Finset.sum_le_sum bound
    _ = f.toFinset.card * 2 ^ n := by simp
    _ ≤ f.length * 2 ^ n := Nat.mul_le_mul_right _ (List.toFinset_card_le f)

/-- There is no nonzero translation on the boundary preserving this relation. -/
theorem no_nonzero_period {n : ℕ} (d : Word n)
    (preserves : ∀ x, Goal (x + d) ↔ Goal x) : d = 0 := by
  funext i
  change d i = 0
  by_contra different
  let x : Word n := fun j => if j = i then both + d i else 0
  have succeeds : Goal (x + d) := by
    refine ⟨i, ?_⟩
    change x i + d i = both
    simp [x, add_assoc, AffineBatchProjection.add_self_zero]
  obtain ⟨j, eq⟩ := (preserves x).mp succeeds
  by_cases same : j = i
  · subst j
    have atBlock : both + d i = both + 0 := by simpa [x] using eq
    exact different (add_left_cancel atBlock)
  · have impossible : (0 : PairBits) = both := by simpa [x, same] using eq
    exact (by decide : (0 : PairBits) ≠ both) impossible

/-- With two or more pairs, the allowed relation forces no nonzero linear row. -/
theorem no_nonzero_constant_row {n : ℕ} (many : 2 ≤ n) (r : Row n) (b : F₂)
    (constant : ∀ x, Goal x → r x = b) : r = 0 := by
  classical
  let single := fun (i : Fin n) (p : PairBits) (j : Fin n) => if i = j then p else 0
  have localZero (i : Fin n) (p : PairBits) : r (single i p) = 0 := by
    have other : ∃ j : Fin n, i ≠ j := by
      by_cases first : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun eq => by
          have value := congrArg Fin.val eq
          simp [first] at value⟩
      · exact ⟨⟨0, by omega⟩, fun eq => first (congrArg Fin.val eq)⟩
    obtain ⟨j, different⟩ := other
    let y := single j both
    have first := constant y ⟨j, by simp [y, single]⟩
    have second := constant (y + single i p) ⟨j, by simp [y, single, different]⟩
    rw [map_add, first] at second
    exact add_left_cancel (second.trans (add_zero b).symm)
  apply LinearMap.ext
  intro x
  change r x = 0
  have split : (∑ i : Fin n, single i (x i)) = x := by
    funext j
    rw [Finset.sum_apply]
    simp [single]
  rw [← split, map_sum]
  simp [localZero]

inductive Variable (n : ℕ) where
  | left (i : Fin n)
  | right (i : Fin n)
  | select (i : Fin n)
  | carry (j : ℕ)

abbrev OrdinaryClause (n : ℕ) := List (Variable n × F₂)

def valuation {n : ℕ} (x : Word n) (pick : Fin n → F₂) (carry : ℕ → F₂) :
    Variable n → F₂
  | .left i => (x i).1
  | .right i => (x i).2
  | .select i => pick i
  | .carry j => carry j

def ordinaryHolds {n : ℕ} (assignment : Variable n → F₂)
    (f : List (OrdinaryClause n)) : Prop :=
  ∀ c ∈ f, ∃ lit ∈ c, assignment lit.1 = lit.2

def block {n : ℕ} (i : Fin n) : List (OrdinaryClause n) :=
  [[(.select i, 0), (.left i, 1)], [(.select i, 0), (.right i, 1)],
    [(.carry i.val, 0), (.carry (i.val + 1), 1)], [(.select i, 0), (.carry (i.val + 1), 1)],
    [(.carry i.val, 1), (.select i, 1), (.carry (i.val + 1), 0)]]

def encoding (n : ℕ) : List (OrdinaryClause n) :=
  [[(.carry 0, 0)], [(.carry n, 1)]] ++ (List.ofFn (block (n := n))).flatten

private theorem literal_cons {n : ℕ} (a : Variable n → F₂)
    (l : Variable n × F₂) (c : OrdinaryClause n) :
    (∃ lit ∈ l :: c, a lit.1 = lit.2) ↔ a l.1 = l.2 ∨ ∃ lit ∈ c, a lit.1 = lit.2 := by
  constructor
  · rintro ⟨lit, inside, hit⟩
    rcases List.mem_cons.mp inside with rfl | inside
    · exact Or.inl hit
    · exact Or.inr ⟨lit, inside, hit⟩
  · rintro (hit | ⟨lit, inside, hit⟩)
    · exact ⟨l, List.mem_cons_self, hit⟩
    · exact ⟨lit, List.mem_cons_of_mem _ inside, hit⟩

private theorem ordinary_cons {n : ℕ} (a : Variable n → F₂)
    (c : OrdinaryClause n) (f : List (OrdinaryClause n)) :
    ordinaryHolds a (c :: f) ↔ (∃ lit ∈ c, a lit.1 = lit.2) ∧ ordinaryHolds a f := by
  constructor
  · intro holds
    exact ⟨holds c List.mem_cons_self, fun r hr => holds r (List.mem_cons_of_mem _ hr)⟩
  · rintro ⟨first, rest⟩ r h
    rcases List.mem_cons.mp h with rfl | h
    · exact first
    · exact rest r h

private theorem no_literals {n : ℕ} (a : Variable n → F₂) :
    ¬ (∃ lit ∈ ([] : OrdinaryClause n), a lit.1 = lit.2) := by simp

private theorem ordinary_empty {n : ℕ} (a : Variable n → F₂) : ordinaryHolds a [] := by
  simp [ordinaryHolds]

private theorem gate (a b s p q : F₂) :
    ((s = 0 ∨ a = 1) ∧ (s = 0 ∨ b = 1) ∧ (p = 0 ∨ q = 1) ∧
      (s = 0 ∨ q = 1) ∧ (p = 1 ∨ s = 1 ∨ q = 0)) ↔
      ((s = 1 → a = 1 ∧ b = 1) ∧ (q = 1 ↔ p = 1 ∨ s = 1)) := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases s with rfl | rfl <;> rcases bit_cases p with rfl | rfl <;>
    rcases bit_cases q with rfl | rfl <;> simp

private theorem block_exact {n : ℕ} (x : Word n) (pick : Fin n → F₂)
    (carry : ℕ → F₂) (i : Fin n) :
    ordinaryHolds (valuation x pick carry) (block i) ↔
      (pick i = 1 → x i = both) ∧
        (carry (i.val + 1) = 1 ↔ carry i.val = 1 ∨ pick i = 1) := by
  simp only [block, ordinary_cons, literal_cons, no_literals, or_false, ordinary_empty,
    and_true, both, Prod.ext_iff]
  exact gate _ _ _ _ _

private theorem encoding_conditions {n : ℕ} (x : Word n) (pick : Fin n → F₂)
    (carry : ℕ → F₂) :
    ordinaryHolds (valuation x pick carry) (encoding n) ↔
      carry 0 = 0 ∧ carry n = 1 ∧
        ∀ i : Fin n, (pick i = 1 → x i = both) ∧
          (carry (i.val + 1) = 1 ↔ carry i.val = 1 ∨ pick i = 1) := by
  simp only [encoding, List.cons_append, List.nil_append, ordinary_cons, literal_cons,
    no_literals, or_false, ← block_exact]
  constructor
  · rintro ⟨first, last, rest⟩
    refine ⟨?_, ?_, fun i c hc => ?_⟩
    · exact first
    · exact last
    · exact rest c (List.mem_flatten.mpr ⟨block i, List.mem_ofFn.mpr ⟨i, rfl⟩, hc⟩)
  · rintro ⟨first, last, rest⟩
    refine ⟨?_, ?_, fun c hc => ?_⟩
    · exact first
    · exact last
    · obtain ⟨b, hb, inside⟩ := List.mem_flatten.mp hc
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
      exact rest i c inside

theorem small_encoding_projects {n : ℕ} (x : Word n) :
    (∃ pick carry, ordinaryHolds (valuation x pick carry) (encoding n)) ↔ Goal x := by
  classical
  constructor
  · rintro ⟨pick, carry, holds⟩
    obtain ⟨first, last, gates⟩ := (encoding_conditions x pick carry).mp holds
    have witness (k : ℕ) (bound : k ≤ n) (active : carry k = 1) :
        ∃ i : Fin n, i.val < k ∧ pick i = 1 := by
      induction k with
      | zero => simp [first] at active
      | succ k ih =>
          let i : Fin n := ⟨k, by omega⟩
          rcases (gates i).2.mp active with prior | now
          · obtain ⟨j, jlt, selected⟩ := ih (by omega) prior
            exact ⟨j, by omega, selected⟩
          · exact ⟨i, Nat.lt_succ_self k, now⟩
    obtain ⟨i, _, selected⟩ := witness n le_rfl last
    exact ⟨i, (gates i).1 selected⟩
  · rintro ⟨i, hi⟩
    let pick : Fin n → F₂ := fun j => if x j = both then 1 else 0
    let carry : ℕ → F₂ := fun k => if ∃ j : Fin n, j.val < k ∧ pick j = 1 then 1 else 0
    have bit (k : ℕ) : carry k = 1 ↔ ∃ j : Fin n, j.val < k ∧ pick j = 1 := by simp [carry]
    refine ⟨pick, carry, (encoding_conditions x pick carry).mpr ⟨?_, ?_, ?_⟩⟩
    · simp [carry]
    · exact (bit n).mpr ⟨i, i.isLt, by simp [pick, hi]⟩
    · intro j
      refine ⟨by simp [pick], ?_⟩
      rw [bit, bit]
      constructor
      · rintro ⟨k, smaller, selected⟩
        by_cases before : k.val < j.val
        · exact Or.inl ⟨k, before, selected⟩
        · have equal : k = j := Fin.ext (by omega)
          exact Or.inr (equal ▸ selected)
      · rintro (⟨k, smaller, selected⟩ | selected)
        · exact ⟨k, by omega, selected⟩
        · exact ⟨j, Nat.lt_succ_self _, selected⟩

theorem small_encoding_width (n : ℕ) : ∀ c ∈ encoding n, c.length ≤ 3 := by
  intro c hc
  unfold encoding at hc
  rcases List.mem_append.mp hc with endpoints | middle
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at endpoints
    rcases endpoints with rfl | rfl <;> simp
  · obtain ⟨b, hb, inside⟩ := List.mem_flatten.mp middle
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    simp only [block, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl <;> simp

theorem small_encoding_length (n : ℕ) : (encoding n).length = 5 * n + 2 := by
  simp only [encoding, List.length_append, List.length_cons, List.length_nil,
    List.length_flatten, List.map_ofFn]
  change 2 + (List.ofFn (fun _ : Fin n => (5 : ℕ))).sum = 5 * n + 2
  rw [List.ofFn_const, List.sum_replicate_nat]
  omega

end AffineProjectionBlowup

#print axioms AffineProjectionBlowup.clauses_times_cube_bound
#print axioms AffineProjectionBlowup.no_nonzero_period
#print axioms AffineProjectionBlowup.no_nonzero_constant_row
#print axioms AffineProjectionBlowup.small_encoding_projects
#print axioms AffineProjectionBlowup.small_encoding_width
#print axioms AffineProjectionBlowup.small_encoding_length
