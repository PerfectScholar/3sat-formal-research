import ResidualCountMarkers
import ResidualThresholdCNF
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! One compact 3-CNF has exponentially many residuals that no bijection
    of satisfying assignments can merge. The same residuals admit one
    representative under directed inclusion of satisfying assignments. -/

namespace ResidualBijectionBarrier

open Cslib.Logic.PL ResidualCountMarkers ResidualThresholdCNF

abbrev width {n : Nat} (i : Fin n) : Nat := lowBits i + 1

abbrev Variable (n : Nat) :=
  Option (Sigma fun i : Fin n => Option (LocalVar (width i)))

def hub {n : Nat} : Variable n := none

def localVar {n : Nat} (i : Fin n) (v : LocalVar (width i)) : Variable n := some ⟨i, some v⟩

def joinVar {n : Nat} (i : Fin n) : Variable n := some ⟨i, none⟩

def highBit {n : Nat} (i : Fin n) : Variable n := localVar i (input (Fin.last (lowBits i)))

def acceptBit {n : Nat} (i : Fin n) : Variable n := localVar i (output (width i))

def raw {n : Nat} (a : Variable n → Bool) (i : Fin n) : Fin (width i) → Bool :=
  fun j => a (localVar i (input j))

def block {n : Nat} (i : Fin n) : CNF (Variable n) :=
  (comparator (width i) (marker i)).relabel (localVar i) ++
    andGate (joinVar i) (hub, true) (highBit i, true)

def selected {n : Nat} (p : Fin n → Bool) (i : Fin n) : Literal (Variable n) :=
  if p i then (acceptBit i, true) else (highBit i, false)

def residual {n : Nat} (p : Fin n → Bool) : CNF (Variable n) :=
  (List.finRange n).flatMap fun i => block i ++ [[selected p i]]

def formula (n : Nat) : CNF (Fin n ⊕ Variable n) :=
  (List.finRange n).flatMap fun i => (block i).relabel Sum.inr ++
    [[(.inl i, false), (.inr (acceptBit i), true)],
     [(.inl i, true), (.inr (highBit i), false)]]

def restrictClause {n : Nat} {V : Type} (p : Fin n → Bool) :
    Clause (Fin n ⊕ V) → Option (Clause V)
  | [] => some []
  | (.inl i, b) :: tail => if p i = b then none else restrictClause p tail
  | (.inr v, b) :: tail => (restrictClause p tail).map ((v, b) :: ·)

private theorem restrict_relabel_clause {n : Nat} {V : Type}
    (p : Fin n → Bool) (c : Clause V) :
    restrictClause p (Clause.relabel Sum.inr c) = some c := by
  induction c with
  | nil => rfl
  | cons literal c ih =>
    rcases literal with ⟨v, b⟩
    change (restrictClause p (Clause.relabel Sum.inr c)).map ((v, b) :: ·) = some ((v, b) :: c)
    rw [ih]
    rfl

theorem restrict_relabel {n : Nat} {V : Type} (p : Fin n → Bool) (f : CNF V) :
    (f.relabel Sum.inr).filterMap (restrictClause p) = f := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    change ((Clause.relabel Sum.inr c) :: CNF.relabel Sum.inr f).filterMap (restrictClause p) = c :: f
    simp [restrict_relabel_clause, ih]

/-- The residuals are exactly obtained by substituting the original selectors
    and dropping the satisfied clauses and false selector literals. -/
theorem restriction_eq {n : Nat} (p : Fin n → Bool) :
    (formula n).filterMap (restrictClause p) = residual p := by
  simp only [formula, residual, List.filterMap_flatMap]
  congr 1
  funext i
  rw [List.filterMap_append, restrict_relabel]
  cases b : p i <;> simp [restrictClause, selected, b]

private theorem block_eval {n : Nat} (a : Variable n → Bool) (i : Fin n) :
    (block i).eval a = true ↔
      (a ∘ localVar i) = complete (width i) (marker i) (raw a i) ∧
      a (joinVar i) = (a hub && a (highBit i)) := by
  have readTrue (b : Bool) : (b == true) = b := by cases b <;> rfl
  simp only [block, CNF.eval_append, Bool.and_eq_true, CNF.eval_relabel, comparator_eval,
    andGate_eval, Literal.eval_mk, readTrue]
  rfl

private theorem low_choice_iff (k : Nat) (x : Fin (k + 1) → Bool) :
    x (Fin.last k) = false ↔ (word (k + 1) x).toNat < 2 ^ k := by
  have lo := (word k (x ∘ Fin.castSucc)).isLt
  simp only [word, BitVec.toNat_cons', Nat.shiftLeft_eq]
  cases x (Fin.last k) <;> simp [*]

theorem residual_eval_iff {n : Nat} (p : Fin n → Bool) (a : Variable n → Bool) :
    (residual p).eval a = true ↔ ∀ i,
      (a ∘ localVar i) = complete (width i) (marker i) (raw a i) ∧
      a (joinVar i) = (a hub && a (highBit i)) ∧
      (word (width i) (raw a i)).toNat < limit p i := by
  unfold residual
  rw [CNF.eval_flatMap_eq_true_iff]
  have one (i : Fin n) :
      (block i ++ [[selected p i]]).eval a = true ↔
        (a ∘ localVar i) = complete (width i) (marker i) (raw a i) ∧
        a (joinVar i) = (a hub && a (highBit i)) ∧
        (word (width i) (raw a i)).toNat < limit p i := by
    simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_cons, Clause.eval_cons,
      Clause.eval_nil, CNF.eval_nil, Bool.or_false, Bool.and_true, Literal.eval_eq_true_iff, block_eval]
    constructor
    · rintro ⟨⟨values, join⟩, good⟩
      refine ⟨values, join, ?_⟩
      cases b : p i with
      | false =>
        have hb : raw a i (Fin.last (lowBits i)) = false := by
          simpa [selected, b, raw, highBit] using good
        simpa [limit, b, width] using (low_choice_iff _ _).mp hb
      | true =>
        have out := congrFun values (output (width i))
        have h : a (acceptBit i) = true := by simpa [selected, b] using good
        rw [complete_output] at out
        rw [show (a ∘ localVar i) (output (width i)) = a (acceptBit i) from rfl, h] at out
        simpa [limit, b] using (of_decide_eq_true out.symm)
    · rintro ⟨values, join, good⟩
      refine ⟨⟨values, join⟩, ?_⟩
      cases b : p i with
      | false =>
        have hb := (low_choice_iff (lowBits i) (raw a i)).mpr (by simpa [limit, b, width] using good)
        simpa [selected, b, raw, highBit] using hb
      | true =>
        have out := congrFun values (output (width i))
        rw [complete_output] at out
        have hb : (word (width i) (raw a i)).toNat < marker i := by simpa [limit, b] using good
        rw [decide_eq_true hb] at out
        simpa [selected, b, acceptBit, Function.comp_def] using out
  constructor
  · intro h i
    exact (one i).mp (h i (List.mem_finRange i))
  · intro h i _
    exact (one i).mpr (h i)

private theorem limit_le_marker {n : Nat} (p : Fin n → Bool) (i : Fin n) :
    limit p i ≤ marker i := by
  cases b : p i <;> simp [limit, b, low_le_marker]

private theorem limit_lt_top {n : Nat} (p : Fin n → Bool) (i : Fin n) :
    limit p i < 2 ^ width i := (limit_le_marker p i).trans_lt (marker_lt_top i)

theorem allHighDominates {n : Nat} (p : Fin n → Bool) (a : Variable n → Bool)
    (h : (residual p).eval a = true) : (residual (fun _ => true)).eval a = true := by
  apply (residual_eval_iff _ _).mpr
  intro i
  obtain ⟨eq, join, small⟩ := (residual_eval_iff _ _).mp h i
  exact ⟨eq, join, by simpa [limit] using small.trans_le (limit_le_marker p i)⟩

/-- One representative preserves all witnesses even after adjoining an
    arbitrary context over the live variables. -/
theorem allHighPreservesEveryContext {n : Nat} (context : (Variable n → Bool) → Prop) :
    (∃ p, ∃ a, (residual p).eval a = true ∧ context a) ↔
      ∃ a, (residual (fun _ => true)).eval a = true ∧ context a := by
  constructor
  · rintro ⟨p, a, h, ctx⟩
    exact ⟨a, allHighDominates p a h, ctx⟩
  · rintro ⟨a, h, ctx⟩
    exact ⟨fun _ => true, a, h, ctx⟩

def extend {n : Nat} (z : Bool) (x : ∀ i : Fin n, Fin (width i) → Bool) :
    Variable n → Bool
  | none => z
  | some ⟨i, none⟩ => z && x i (Fin.last (lowBits i))
  | some ⟨i, some v⟩ => complete (width i) (marker i) (x i) v

@[simp] theorem raw_extend {n : Nat} (z : Bool) (x : ∀ i : Fin n, Fin (width i) → Bool)
    (i : Fin n) : raw (extend z x) i = x i := by
  funext j
  exact complete_input _ _ _ _

private theorem extend_eval {n : Nat} (p : Fin n → Bool) (z : Bool)
    (x : ∀ i : Fin n, Fin (width i) → Bool)
    (bounds : ∀ i, (word (width i) (x i)).toNat < limit p i) :
    (residual p).eval (extend z x) = true := by
  apply (residual_eval_iff _ _).mpr
  intro i
  rw [raw_extend]
  refine ⟨rfl, ?_, bounds i⟩
  change (z && x i (Fin.last (lowBits i))) =
    (z && complete (width i) (marker i) (x i) (input (Fin.last (lowBits i))))
  rw [complete_input]

abbrev Models {n : Nat} (p : Fin n → Bool) :=
  {a : Variable n → Bool // (residual p).eval a = true}

abbrev Choices {n : Nat} (p : Fin n → Bool) :=
  Bool × ((i : Fin n) → Fin (limit p i))

private def widen {n : Nat} {p : Fin n → Bool} {i : Fin n} (v : Fin (limit p i)) :
    Fin (2 ^ width i) := ⟨v.val, v.isLt.trans (limit_lt_top p i)⟩

private def bitsOf {n : Nat} {p : Fin n → Bool} (v : (i : Fin n) → Fin (limit p i))
    (i : Fin n) : Fin (width i) → Bool :=
  (wordEquiv (width i)).symm (widen (v i))

private theorem bitsOf_value {n : Nat} {p : Fin n → Bool} (v : (i : Fin n) → Fin (limit p i))
    (i : Fin n) : (word (width i) (bitsOf v i)).toNat = (v i).val := by
  change ((wordEquiv (width i)) ((wordEquiv (width i)).symm (widen (v i)))).val = (v i).val
  rw [Equiv.apply_symm_apply]
  rfl

private def readChoices {n : Nat} (p : Fin n → Bool) (model : Models p) : Choices p :=
  (model.val hub, fun i => ⟨(word (width i) (raw model.val i)).toNat,
    ((residual_eval_iff _ _).mp model.property i).2.2⟩)

def modelEquiv {n : Nat} (p : Fin n → Bool) : Models p ≃ Choices p where
  toFun := readChoices p
  invFun pair := ⟨extend pair.1 (bitsOf pair.2), extend_eval p _ _ fun i => by
    rw [bitsOf_value]
    exact (pair.2 i).isLt⟩
  left_inv model := by
    have recover (i : Fin n) : bitsOf (readChoices p model).2 i = raw model.val i := by
      apply (wordEquiv (width i)).injective
      unfold bitsOf
      rw [Equiv.apply_symm_apply]
      rfl
    apply Subtype.ext
    funext v
    cases v with
    | none => rfl
    | some packed =>
      rcases packed with ⟨i, channel⟩
      obtain ⟨values, join, _⟩ := (residual_eval_iff _ _).mp model.property i
      cases channel with
      | none =>
        change (model.val hub && bitsOf (readChoices p model).2 i (Fin.last (lowBits i))) =
          model.val (joinVar i)
        rw [recover]
        exact join.symm
      | some v =>
        change complete (width i) (marker i) (bitsOf (readChoices p model).2 i) v =
          model.val (localVar i v)
        rw [recover]
        exact (congrFun values v).symm
  right_inv pair := by
    apply Prod.ext
    · rfl
    · funext i
      apply Fin.ext
      change (word (width i) (raw (extend pair.1 (bitsOf pair.2)) i)).toNat = (pair.2 i).val
      rw [raw_extend, bitsOf_value]

theorem model_count {n : Nat} (p : Fin n → Bool) : Fintype.card (Models p) = count p := by
  rw [Fintype.card_congr (modelEquiv p)]
  simp [Choices, count, Fintype.card_prod, Fintype.card_pi]

theorem noBijection {n : Nat} {p q : Fin n → Bool}
    (different : p ≠ q) (e : Models p ≃ Models q) : False := by
  have matching := Fintype.card_congr e
  rw [model_count, model_count] at matching
  exact different (counts_separate_with_free_bits (a := 0) (b := 0) (by simpa using matching))

theorem distinct_keys {n : Nat} {Key : Type} (key : (Fin n → Bool) → Key)
    (sound : ∀ p q, key p = key q → Nonempty (Models p ≃ Models q)) :
    Function.Injective key := by
  intro p q eq
  by_contra different
  obtain ⟨bijection⟩ := sound p q eq
  exact noBijection different bijection

theorem exponential_key_bound {n : Nat} {Key : Type} [Fintype Key] (key : (Fin n → Bool) → Key)
    (sound : ∀ p q, key p = key q → Nonempty (Models p ≃ Models q)) :
    2 ^ n ≤ Fintype.card Key := by
  simpa using Fintype.card_le_of_injective key (distinct_keys key sound)

theorem formula_width (n : Nat) : WidthThree (formula n) := by
  intro c member
  obtain ⟨i, _, hc⟩ := List.mem_flatMap.mp member
  rcases List.mem_append.mp hc with h | h
  · obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp h
    rcases List.mem_append.mp oldMember with comparatorClause | joinClause
    · obtain ⟨original, beforeLabel, rfl⟩ := List.mem_map.mp comparatorClause
      simpa [Clause.relabel] using comparator_width (width i) (marker i) original beforeLabel
    · simp only [andGate, List.mem_cons, List.not_mem_nil, or_false] at joinClause
      rcases joinClause with rfl | rfl | rfl <;> simp [Clause.relabel]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp

theorem formula_clause_bound (n : Nat) :
    (formula n).length ≤ n * (3 * (n * n + n + 3) + 6) := by
  let entry (i : Fin n) : CNF (Fin n ⊕ Variable n) :=
    (block i).relabel Sum.inr ++
      [[(.inl i, false), (.inr (acceptBit i), true)],
       [(.inl i, true), (.inr (highBit i), false)]]
  let cap := 3 * (n * n + n + 3) + 6
  have each (i : Fin n) : (entry i).length ≤ cap := by
    have size := lowBits_bound i
    simp only [entry, block, CNF.relabel, List.length_append, List.length_map, comparator_length,
      andGate, List.length_cons, List.length_nil, cap, width]
    omega
  have total (l : List (Fin n)) : (l.flatMap entry).length ≤ l.length * cap := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul,
        Nat.add_comm (l.length * cap) cap]
      exact Nat.add_le_add (each i) ih
  simpa [formula, entry, cap] using total (List.finRange n)

theorem formula_variable_bound (n : Nat) :
    Fintype.card (Fin n ⊕ Variable n) ≤ n + (n * (2 * (n * n + n + 3) + 2) + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin]
  apply Nat.add_le_add_left
  simp only [Variable, Fintype.card_option, Fintype.card_sigma]
  apply Nat.add_le_add_right
  calc
    (∑ i : Fin n, (Fintype.card (LocalVar (width i)) + 1)) ≤
        ∑ _i : Fin n, (2 * (n * n + n + 3) + 2) := by
      apply Finset.sum_le_sum
      intro i _
      have size := lowBits_bound i
      simp only [LocalVar, Fintype.card_sum, Fintype.card_fin, width]
      omega
    _ = n * (2 * (n * n + n + 3) + 2) := by simp

end ResidualBijectionBarrier

#print axioms ResidualBijectionBarrier.restriction_eq
#print axioms ResidualBijectionBarrier.allHighPreservesEveryContext
#print axioms ResidualBijectionBarrier.model_count
#print axioms ResidualBijectionBarrier.exponential_key_bound
#print axioms ResidualBijectionBarrier.formula_clause_bound
#print axioms ResidualBijectionBarrier.formula_variable_bound
