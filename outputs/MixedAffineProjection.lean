import AffineAuxiliaryProjection

/-! Detach recovered gate clauses and project away coordinates private to affine rows. -/
namespace MixedAffineProjection

open Cslib.Logic.PL AffineGateRows AffineAuxiliaryProjection
open WitnessRepairIteration (active)
open SignedPropagationSubstitution (active_spec)
open Finset
open scoped BigOperators

def recovered {n : Nat} (f : CNF (Fin n)) : List (Gate n) := (candidates n).filter (detects f)

def covered {n : Nat} (gateClauses : CNF (Fin n)) (c : Clause (Fin n)) : Bool :=
  gateClauses.any fun gateClause => gateClause.all (fun l => c.contains l)

structure System (n : Nat) where
  rows : List (Equation n)
  rest : CNF (Fin n)

def detach {n : Nat} (f : CNF (Fin n)) : System n :=
  let gates := recovered f
  let gateClauses := gates.flatMap clauses
  ⟨gates.map gateRow, f.filter fun c => !covered gateClauses c⟩

def Valid {n : Nat} (s : System n) (a : Fin n → Bool) : Prop :=
  Holds s.rows a ∧ s.rest.eval a = true

theorem detach_exact {n : Nat} (f : CNF (Fin n)) (a : Fin n → Bool) :
    Valid (detach f) a ↔ f.eval a = true := by
  constructor
  · rintro ⟨rows, remainder⟩
    apply (CNF.eval_eq_true_iff _ _).mpr
    intro c present
    cases found : covered ((recovered f).flatMap clauses) c
    · apply (CNF.eval_eq_true_iff _ _).mp remainder
      exact List.mem_filter.mpr ⟨present, by simp [found]⟩
    · obtain ⟨d, source, inclusion⟩ := List.any_eq_true.mp found
      obtain ⟨g, gMem, fromGate⟩ := List.mem_flatMap.mp source
      have gateTrue := (evaluate_gate a g).mp (rows (gateRow g)
        (List.mem_map.mpr ⟨g, gMem, rfl⟩))
      have dTrue := (CNF.eval_eq_true_iff _ _).mp gateTrue d fromGate
      obtain ⟨l, ld, hl⟩ := List.any_eq_true.mp dTrue
      have lc : l ∈ c := by simpa using List.all_eq_true.mp inclusion l ld
      exact List.any_eq_true.mpr ⟨l, lc, hl⟩
  · intro source
    refine ⟨?_, (CNF.eval_eq_true_iff _ _).mpr ?_⟩
    · intro r member
      have same : (detach f).rows = extract f := rfl
      have member' := same ▸ member
      exact LinearMap.mem_ker.mp (extracted_vanishes f a source
        (BinaryRowRemainder.inSpan_of_member _ member'))
    · intro c member
      exact (CNF.eval_eq_true_iff _ _).mp source c (List.mem_filter.mp member).1

def Eligible {n : Nat} (rest : CNF (Fin n)) (hidden : List (Fin n)) : Prop :=
  ∀ x ∈ active rest, x ∉ hidden

def Agrees {n : Nat} (hidden : List (Fin n)) (a b : Fin n → Bool) : Prop :=
  ∀ x ∉ hidden, a x = b x

private theorem core_agrees {n : Nat} (f : CNF (Fin n)) (hidden : List (Fin n)) (a b : Fin n → Bool)
    (eligible : Eligible f hidden) (agrees : Agrees hidden a b) : f.eval a = f.eval b := by
  have preserve (x y : Fin n → Bool) (same : Agrees hidden x y) (model : f.eval x = true) :
      f.eval y = true := by
    apply (CNF.eval_eq_true_iff _ _).mpr
    intro c present
    have clauseTrue := (CNF.eval_eq_true_iff _ _).mp model c present
    obtain ⟨l, member, litTrue⟩ := List.any_eq_true.mp clauseTrue
    have appears := active_spec.mpr ⟨c, present, l, member, rfl⟩
    have eq := same l.1 (eligible l.1 appears)
    apply List.any_eq_true.mpr
    refine ⟨l, member, ?_⟩
    simpa only [Literal.eval_eq_true_iff, ← eq] using litTrue
  exact Bool.eq_iff_iff.mpr ⟨preserve a b agrees, preserve b a (fun x hx => (agrees x hx).symm)⟩

private theorem row_agrees {n : Nat} (row : Equation n) (hidden : List (Fin n)) (a b : Fin n → Bool)
    (zeros : ∀ x ∈ hidden, row (some x) = 0) (agrees : Agrees hidden a b) :
    evaluate a row = evaluate b row := by
  change (∑ i, row i * encoded a i) = ∑ i, row i * encoded b i
  apply sum_congr rfl
  intro i _
  cases i with
  | none => rfl
  | some x =>
    by_cases h : x ∈ hidden
    · simp [zeros x h]
    · simp only [encoded, agrees x h]

structure Projected (n : Nat) where
  constraints : System n
  trail : List (Record n)

def project {n : Nat} (s : System n) (hidden : List (Fin n)) : Projected n :=
  let result := reduce hidden s.rows
  ⟨⟨compactRows hidden result.1, s.rest⟩, result.2⟩

theorem project_lifts {n : Nat} (s : System n) (hidden : List (Fin n)) (a : Fin n → Bool)
    (eligible : Eligible s.rest hidden) (valid : Valid (project s hidden).constraints a) :
    Valid s (lift (project s hidden).trail a) ∧ Agrees hidden (lift (project s hidden).trail a) a := by
  have agrees : Agrees hidden (lift (project s hidden).trail a) a :=
    fun x hx => lift_visible hidden s.rows a x hx
  have rows := lifted hidden s.rows a ((compact_holds _ _ _).mp valid.1)
  have native := core_agrees s.rest hidden (lift (project s hidden).trail a) a eligible agrees
  exact ⟨⟨rows, native.trans valid.2⟩, agrees⟩

theorem projection_exact {n : Nat} (s : System n) (hidden : List (Fin n)) (a : Fin n → Bool)
    (eligible : Eligible s.rest hidden) :
    Valid (project s hidden).constraints a ↔ ∃ b, Valid s b ∧ Agrees hidden b a := by
  constructor
  · intro valid
    exact ⟨lift (project s hidden).trail a, project_lifts s hidden a eligible valid⟩
  · rintro ⟨b, ⟨rows, core⟩, same⟩
    have passes := projected hidden s.rows b rows
    refine ⟨(compact_holds _ _ _).mpr ?_, (core_agrees s.rest hidden b a eligible same).symm ▸ core⟩
    intro r present
    have zeros : ∀ x ∈ hidden, r (some x) = 0 :=
      fun x hx => hidden_zero hidden s.rows x hx r present
    rw [← row_agrees r hidden b a zeros same]
    exact passes r present

def auxiliary {n : Nat} (s : System n) : List (Fin n) :=
  (List.finRange n).filter fun x => decide (x ∉ active s.rest)

theorem auxiliary_mem {n : Nat} (s : System n) (x : Fin n) :
    x ∈ auxiliary s ↔ x ∉ active s.rest := by
  simp [auxiliary]

theorem auxiliary_eligible {n : Nat} (s : System n) : Eligible s.rest (auxiliary s) :=
  fun x hx hidden => (auxiliary_mem s x).mp hidden hx

def transform {n : Nat} (f : CNF (Fin n)) : Projected n :=
  let s := detach f
  project s (auxiliary s)

theorem transform_exact {n : Nat} (f : CNF (Fin n)) (a : Fin n → Bool) :
    Valid (transform f).constraints a ↔
      ∃ b, f.eval b = true ∧ Agrees (auxiliary (detach f)) b a := by
  rw [transform, projection_exact _ _ _ (auxiliary_eligible _)]
  exact exists_congr (fun b => and_congr (detach_exact f b) Iff.rfl)

theorem transform_lifts {n : Nat} (f : CNF (Fin n)) (a : Fin n → Bool)
    (accepts : Valid (transform f).constraints a) :
    f.eval (lift (transform f).trail a) = true := by
  exact (detach_exact _ _).mp (project_lifts _ _ _ (auxiliary_eligible _) accepts).1

theorem transform_sat {n : Nat} (f : CNF (Fin n)) :
    (∃ a, Valid (transform f).constraints a) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a, valid⟩
    exact ⟨_, transform_lifts f a valid⟩
  · rintro ⟨a, model⟩
    exact ⟨a, (transform_exact f a).mpr ⟨a, model, fun _ _ => rfl⟩⟩

theorem transform_in_context {n : Nat} (f : CNF (Fin n)) (context : (Fin n → Bool) → Prop)
    (dependsOnVisible : ∀ a b, Agrees (auxiliary (detach f)) a b → (context a ↔ context b)) :
    (∃ a, Valid (transform f).constraints a ∧ context a) ↔
      ∃ b, f.eval b = true ∧ context b := by
  constructor
  · rintro ⟨a, valid, additional⟩
    obtain ⟨b, model, same⟩ := (transform_exact f a).mp valid
    exact ⟨b, model, (dependsOnVisible b a same).mpr additional⟩
  · rintro ⟨b, model, additional⟩
    exact ⟨b, (transform_exact f b).mpr ⟨b, model, fun _ _ => rfl⟩, additional⟩

theorem absent_coordinate {n : Nat} (f : CNF (Fin n)) (x : Fin n)
    (absent : x ∉ active (detach f).rest)
    (row : Equation n) (member : row ∈ (transform f).constraints.rows) : row (some x) = 0 :=
  compact_hidden_zero (auxiliary (detach f)) (detach f).rows x
    ((auxiliary_mem _ _).mpr absent) row member

theorem transform_row_count {n : Nat} (f : CNF (Fin n)) :
    (transform f).constraints.rows.length ≤ 1 + (active (detach f).rest).card := by
  have visible : (visibleVars (auxiliary (detach f))).toFinset = active (detach f).rest := by
    ext x
    rw [List.mem_toFinset, visibleVars_mem, auxiliary_mem, not_not]
  have unique : (visibleVars (auxiliary (detach f))).Nodup :=
    (List.nodup_finRange _).filter _
  have length := List.toFinset_card_of_nodup unique
  rw [visible] at length
  change (compact (auxiliary (detach f)) (detach f).rows).length ≤ _
  rw [length]
  exact compact_size _ _

end MixedAffineProjection

#print axioms MixedAffineProjection.detach_exact
#print axioms MixedAffineProjection.projection_exact
#print axioms MixedAffineProjection.transform_lifts
#print axioms MixedAffineProjection.transform_sat
#print axioms MixedAffineProjection.transform_in_context
#print axioms MixedAffineProjection.absent_coordinate
#print axioms MixedAffineProjection.transform_row_count
