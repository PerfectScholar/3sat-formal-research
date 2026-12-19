import AffineHullPropagation
import Mathlib.Data.List.FinRange

/-! A linear-size SAT encoding with pairwise different scopes and no initial affine consequences. -/

namespace AffineHullBlindCNF

open AffinePivotDefect (F₂)
open AffineHullPropagation Cslib.Logic.PL Finset

variable {I : Type} {m : Nat}

def decode {A : Type} (x : A → F₂) (i : A) : Bool := decide (x i = 1)

def clauseModels {A : Type} (c : Clause A) : Set (A → F₂) :=
  {x | c.eval (decode x) = true}

theorem clause_full_hull {A : Type} [DecidableEq A] (c : Clause A)
    {a b : A} {p q : Bool} (left : (a, p) ∈ c) (right : (b, q) ∈ c) (different : a ≠ b) :
    affineSpan F₂ (clauseModels c) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  let u : F₂ := if p then 1 else 0
  let v : F₂ := if q then 1 else 0
  let leftPoint := Function.update x a u
  let rightPoint := Function.update x b v
  let bothPoint := Function.update leftPoint b v
  have decLeft : decide (u = 1) = p := by cases p <;> decide
  have decRight : decide (v = 1) = q := by cases q <;> decide
  have leftFits : leftPoint ∈ clauseModels c :=
    (Clause.eval_eq_true_iff _ _).mpr ⟨(a, p), left, by
      simpa [leftPoint, decode] using decLeft⟩
  have rightFits : rightPoint ∈ clauseModels c :=
    (Clause.eval_eq_true_iff _ _).mpr ⟨(b, q), right, by
      simpa [rightPoint, decode] using decRight⟩
  have bothFits : bothPoint ∈ clauseModels c :=
    (Clause.eval_eq_true_iff _ _).mpr ⟨(b, q), right, by
      simpa [bothPoint, decode] using decRight⟩
  have same : leftPoint - bothPoint + rightPoint = x := by
    funext i
    change leftPoint i - bothPoint i + rightPoint i = x i
    by_cases ha : i = a
    · subst i
      simp [leftPoint, bothPoint, rightPoint, different]
    · by_cases hb : i = b
      · subst i
        simp [leftPoint, bothPoint, rightPoint, different.symm]
      · simp [leftPoint, bothPoint, rightPoint, ha, hb]
  have reproduced := (affineSpan F₂ (clauseModels c)).smul_vsub_vadd_mem (1 : F₂)
    (subset_affineSpan F₂ _ leftFits) (subset_affineSpan F₂ _ bothFits)
    (subset_affineSpan F₂ _ rightFits)
  rw [one_smul] at reproduced
  change leftPoint - bothPoint + rightPoint ∈ affineSpan F₂ (clauseModels c) at reproduced
  rwa [same] at reproduced

def clauseBlock {A : Type} (c : Clause A) : Block (A → F₂) (A → F₂) :=
  ⟨LinearMap.id, clauseModels c⟩

theorem clause_fixed {A : Type} [DecidableEq A] (c : Clause A)
    {a b : A} {p q : Bool} (left : (a, p) ∈ c) (right : (b, q) ∈ c) (different : a ≠ b) :
    tighten (clauseBlock c) (⊤ : AffineSubspace F₂ (A → F₂)) = ⊤ := by
  apply top_fixed_of_full_hull
  exact clause_full_hull c left right different

theorem clause_fixed_with_any_view {A W : Type} [DecidableEq A]
    [AddCommGroup W] [Module F₂ W] (c : Clause A) (b : Block (A → F₂) W)
    (represents : b.view ⁻¹' b.allowed = clauseModels c)
    {a b' : A} {p q : Bool} (left : (a, p) ∈ c) (right : (b', q) ∈ c) (different : a ≠ b') :
    tighten b ⊤ = ⊤ := by
  apply top_fixed_of_full_hull
  rw [represents, clause_full_hull c left right different]

abbrev Source (I : Type) (m : Nat) := Fin m → Fin 3 → Literal I

inductive Variable (I : Type) (m : Nat) where
  | original (name : I)
  | occurrence (clause : Fin m) (slot : Fin 3)
  | shadow (clause : Fin m) (slot : Fin 3)
  deriving DecidableEq

inductive Token (m : Nat) where
  | main (clause : Fin m)
  | enter (clause : Fin m) (slot : Fin 3)
  | step (clause : Fin m) (slot : Fin 3)
  | leave (clause : Fin m) (slot : Fin 3)

def implication {A : Type} (antecedent consequent : A) : Clause A :=
  [(antecedent, false), (consequent, true)]

def clause (f : Source I m) : Token m → Clause (Variable I m)
  | .main c => [(.occurrence c 0, (f c 0).2), (.occurrence c 1, (f c 1).2),
      (.occurrence c 2, (f c 2).2)]
  | .enter c i => implication (.original (f c i).1) (.occurrence c i)
  | .step c i => implication (.occurrence c i) (.shadow c i)
  | .leave c i => implication (.shadow c i) (.original (f c i).1)

def tokens (m : Nat) : List (Token m) :=
  (List.finRange m).flatMap fun c =>
    .main c :: (List.finRange 3).flatMap fun i =>
      [.enter c i, .step c i, .leave c i]

theorem tokens_all (t : Token m) : t ∈ tokens m := by
  unfold tokens
  cases t with
  | main c =>
    exact List.mem_flatMap.mpr ⟨c, List.mem_finRange c, List.mem_cons_self⟩
  | enter c i =>
    exact List.mem_flatMap.mpr ⟨c, List.mem_finRange c, List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩)⟩
  | step c i =>
    exact List.mem_flatMap.mpr ⟨c, List.mem_finRange c, List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩)⟩
  | leave c i =>
    exact List.mem_flatMap.mpr ⟨c, List.mem_finRange c, List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩)⟩

def encoding (f : Source I m) : CNF (Variable I m) := (tokens m).map (clause f)

def sourceCNF (f : Source I m) : CNF I :=
  (List.finRange m).map fun c => [f c 0, f c 1, f c 2]

theorem encoding_length (f : Source I m) : (encoding f).length = 10 * m := by
  simp [encoding, tokens, List.length_flatMap, Nat.mul_comm]

theorem token_width (f : Source I m) (t : Token m) : (clause f t).length ≤ 3 := by
  cases t <;> simp [clause, implication]

private theorem cycle_exact (a b c : Bool) :
    ((a = false ∨ b = true) ∧ (b = false ∨ c = true) ∧ (c = false ∨ a = true)) ↔
      b = a ∧ c = a := by
  cases a <;> cases b <;> cases c <;> simp

private theorem implication_eval {A : Type} (y : A → Bool) (a b : A) :
    (implication a b).eval y = true ↔ y a = false ∨ y b = true := by
  simp [implication]

private theorem encoder_all (f : Source I m) (y : Variable I m → Bool) :
    (encoding f).eval y = true ↔ ∀ t, (clause f t).eval y = true := by
  rw [encoding, CNF.eval_map_eq_true_iff]
  exact ⟨fun h t => h t (tokens_all t), fun h t _ => h t⟩

theorem encoding_exact (f : Source I m) :
    (encoding f).Satisfiable ↔ (sourceCNF f).Satisfiable := by
  constructor
  · rintro ⟨y, passes⟩
    let x := fun a => y (.original a)
    have all := (encoder_all f y).mp passes
    have copy (c : Fin m) (i : Fin 3) : y (.occurrence c i) = x (f c i).1 := by
      apply ((cycle_exact (x (f c i).1) (y (.occurrence c i)) (y (.shadow c i))).mp ⟨?_, ?_, ?_⟩).1
      · exact (implication_eval _ _ _).mp (all (.enter c i))
      · exact (implication_eval _ _ _).mp (all (.step c i))
      · exact (implication_eval _ _ _).mp (all (.leave c i))
    refine ⟨x, (CNF.eval_map_eq_true_iff _ _ _).mpr fun c _ => ?_⟩
    simpa [clause, Literal.eval, copy] using all (.main c)
  · rintro ⟨x, passes⟩
    let y : Variable I m → Bool := fun v => match v with
      | .original a => x a
      | .occurrence c i | .shadow c i => x (f c i).1
    refine ⟨y, (encoder_all f y).mpr fun t => ?_⟩
    have source := (CNF.eval_map_eq_true_iff _ _ _).mp passes
    cases t with
    | main c => simpa [clause, Literal.eval, y] using source c (List.mem_finRange c)
    | enter c i => simp [clause, implication_eval, y]
    | step c i => simp [clause, implication_eval, y]
    | leave c i => simp [clause, implication_eval, y]

theorem token_has_two (f : Source I m) (t : Token m) :
    ∃ a b p q, (a, p) ∈ clause f t ∧ (b, q) ∈ clause f t ∧ a ≠ b := by
  cases t with
  | main c =>
    refine ⟨.occurrence c 0, .occurrence c 1, (f c 0).2, (f c 1).2, ?_, ?_, ?_⟩
    · simp [clause]
    · simp [clause]
    · simp
  | enter c i => exact ⟨.original (f c i).1, .occurrence c i, false, true, by simp [clause, implication],
      by simp [clause, implication], by simp⟩
  | step c i => exact ⟨.occurrence c i, .shadow c i, false, true, by simp [clause, implication],
      by simp [clause, implication], by simp⟩
  | leave c i => exact ⟨.shadow c i, .original (f c i).1, false, true, by simp [clause, implication],
      by simp [clause, implication], by simp⟩

def scope [DecidableEq I] (f : Source I m) (t : Token m) : Finset (Variable I m) :=
  ((clause f t).map Prod.fst).toFinset

private def layer : Variable I m → Nat
  | .original _ => 0
  | .occurrence _ _ => 1
  | .shadow _ _ => 2

private def kind : Token m → Fin 4
  | .main _ => 0
  | .enter _ _ => 1
  | .step _ _ => 2
  | .leave _ _ => 3

private def layerSignature (kind : Fin 4) : Finset Nat :=
  match kind.val with
  | 0 => {1}
  | 1 => {0, 1}
  | 2 => {1, 2}
  | _ => {2, 0}

private theorem computed_signature [DecidableEq I] (f : Source I m) (t : Token m) :
    (scope f t).image layer = layerSignature (kind t) := by
  cases t <;> simp [scope, clause, implication, layer, kind, layerSignature]

private theorem layerSignature_injective : Function.Injective layerSignature := by
  have exhaustive : ∀ a b : Fin 4, layerSignature a = layerSignature b → a = b := by decide
  exact fun a b h => exhaustive a b h

theorem scope_injective [DecidableEq I] (f : Source I m) : Function.Injective (scope f) := by
  intro t u equal
  have sameKind : kind t = kind u := by
    apply layerSignature_injective
    exact (computed_signature f t).symm.trans
      ((congrArg (Finset.image layer) equal).trans (computed_signature f u))
  have tag := congrArg Fin.val sameKind
  cases t <;> cases u <;> simp [kind] at tag
  case main.main a b =>
    have member : Variable.occurrence a 0 ∈ scope f (.main b) :=
      equal ▸ (by simp [scope, clause] : Variable.occurrence a 0 ∈ scope f (.main a))
    have same : a = b := by simpa [scope, clause] using member
    rw [same]
  case enter.enter a i b j =>
    have member : Variable.occurrence a i ∈ scope f (.enter b j) :=
      equal ▸ (by simp [scope, clause, implication] : Variable.occurrence a i ∈ scope f (.enter a i))
    obtain ⟨rfl, rfl⟩ : a = b ∧ i = j := by simpa [scope, clause, implication] using member
    rfl
  case step.step a i b j =>
    have member : Variable.occurrence a i ∈ scope f (.step b j) :=
      equal ▸ (by simp [scope, clause, implication] : Variable.occurrence a i ∈ scope f (.step a i))
    obtain ⟨rfl, rfl⟩ : a = b ∧ i = j := by simpa [scope, clause, implication] using member
    rfl
  case leave.leave a i b j =>
    have member : Variable.shadow a i ∈ scope f (.leave b j) :=
      equal ▸ (by simp [scope, clause, implication] : Variable.shadow a i ∈ scope f (.leave a i))
    obtain ⟨rfl, rfl⟩ : a = b ∧ i = j := by simpa [scope, clause, implication] using member
    rfl

theorem equal_scope_equal_clause [DecidableEq I] (f : Source I m) {c d : Clause (Variable I m)}
    (hc : c ∈ encoding f) (hd : d ∈ encoding f)
    (same : (c.map Prod.fst).toFinset = (d.map Prod.fst).toFinset) : c = d := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hd
  exact congrArg (clause f) (scope_injective f same)

theorem encoding_unchanged [DecidableEq I] (f : Source I m) :
    sweep ((encoding f).map clauseBlock)
      (⊤ : AffineSubspace F₂ (Variable I m → F₂)) = ⊤ := by
  apply (sweep_fixed_iff _ _).mpr
  intro b member
  obtain ⟨c, found, rfl⟩ := List.mem_map.mp member
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp found
  obtain ⟨a, b, p, q, left, right, different⟩ := token_has_two f t
  exact clause_fixed _ left right different

def sourceFromCNF (f : CNF I) (width : ∀ c ∈ f, c.length = 3) : Source I f.length :=
  fun row slot =>
    (f.get row)[slot.val]'(by
      have count := width (f.get row) (List.get_mem f row)
      have valid := slot.isLt
      omega)

theorem sourceFromCNF_replays (f : CNF I) (width : ∀ c ∈ f, c.length = 3) :
    sourceCNF (sourceFromCNF f width) = f := by
  calc
    _ = (List.finRange f.length).map f.get := by
      apply List.map_congr_left
      intro row _
      exact (List.eq_getElem_of_length_eq_three (f.get row)
        (width (f.get row) (List.get_mem f row))).symm
    _ = _ := List.map_get_finRange f

theorem exact_width_three_can_be_blind [DecidableEq I] (f : CNF I)
    (width : ∀ c ∈ f, c.length = 3) :
    ∃ g : CNF (Variable I f.length), g.length = 10 * f.length ∧
      (∀ c ∈ g, c.length ≤ 3) ∧ (g.Satisfiable ↔ f.Satisfiable) ∧
      (∀ a ∈ g, ∀ b ∈ g, (a.map Prod.fst).toFinset = (b.map Prod.fst).toFinset → a = b) ∧
      sweep (g.map clauseBlock) (⊤ : AffineSubspace F₂ (Variable I f.length → F₂)) = ⊤ := by
  let source := sourceFromCNF f width
  refine ⟨encoding source, encoding_length _, ?_, ?_, ?_, encoding_unchanged _⟩
  · intro c hc
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
    exact token_width _ t
  · rw [encoding_exact, sourceFromCNF_replays]
  · intro a ha b hb same
    exact equal_scope_equal_clause _ ha hb same

private def opposed : Source Unit 2 := fun row _ => ((), decide (row = 0))

theorem explicit_blind_unsat :
    ¬ (encoding opposed).Satisfiable ∧
      sweep ((encoding opposed).map clauseBlock) (⊤ : AffineSubspace F₂ (Variable Unit 2 → F₂)) = ⊤ := by
  refine ⟨?_, encoding_unchanged _⟩
  rw [encoding_exact]
  rintro ⟨x, holds⟩
  have every := (CNF.eval_map_eq_true_iff _ _ _).mp holds
  have h0 := every (0 : Fin 2) (List.mem_finRange 0)
  have h1 := every (1 : Fin 2) (List.mem_finRange 1)
  have yes : x () = true := by simpa [opposed, Literal.eval] using h0
  have no : x () = false := by simpa [opposed, Literal.eval] using h1
  rw [yes] at no
  contradiction

end AffineHullBlindCNF

#print axioms AffineHullBlindCNF.clause_full_hull
#print axioms AffineHullBlindCNF.encoding_length
#print axioms AffineHullBlindCNF.encoding_exact
#print axioms AffineHullBlindCNF.scope_injective
#print axioms AffineHullBlindCNF.encoding_unchanged
#print axioms AffineHullBlindCNF.exact_width_three_can_be_blind
#print axioms AffineHullBlindCNF.explicit_blind_unsat
