import ResidualSemanticSupportExpander

namespace CanonicalResidual.SemanticSupport

open Cslib.Logic.PL

section Pruning

variable {A : Type*}

def excludes (scope : Finset A) (word : A → Bool) : Fact A where
  scope := scope
  holds a := ¬∀ x∈scope, a x=word x
  equalOn same := by
    constructor
    · exact fun misses match_ => misses (fun x hx => (same x hx).trans (match_ x hx))
    · exact fun misses match_ => misses (fun x hx => (same x hx).symm.trans (match_ x hx))

def eraseRow (p : Fact A) (word : A → Bool) : Fact A where
  scope := p.scope
  holds a := p.holds a ∧ (excludes p.scope word).holds a
  equalOn same := and_congr (p.equalOn same) ((excludes p.scope word).equalOn same)

theorem derivation_width {input : Fact A → Prop} {k w : Nat} {p : Fact A}
    (proof : Derivation input k w p) : p.scope.card ≤ w := by
  cases proof with
  | input _ fits => exact fits
  | infer _ _ fits _ _ => exact fits

theorem eraseRow_derives {input : Fact A → Prop} {k w : Nat} {p : Fact A}
    (two : 2 ≤ k) (base : Derivation input k w p) (word : A → Bool)
    (checks : List (Fact A)) (small : checks.length ≤ k)
    (earlier : ∀ q∈checks, Derivation input k w q)
    (unsupported : ∀ a, (∀ q∈checks, q.holds a) → (∀ x∈p.scope, a x=word x) → False) :
    Derivation input k w (eraseRow p word) := by
  have width := derivation_width base
  have exclusion : Derivation input k w (excludes p.scope word) :=
    .infer checks small width earlier unsupported
  refine .infer [p,excludes p.scope word] two width ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact base
    · exact exclusion
  · intro a satisfies
    exact ⟨satisfies p (by simp),satisfies (excludes p.scope word) (by simp)⟩

inductive RowDerivation (input : Fact A → Prop) (fanIn width : Nat) : Fact A → Prop
  | input {p : Fact A} (source : input p) (fits : p.scope.card ≤ width) : RowDerivation input fanIn width p
  | drop {p : Fact A} (word : A → Bool) (base : RowDerivation input fanIn width p)
      (checks : List (Fact A)) (small : checks.length ≤ fanIn)
      (earlier : ∀ q∈checks, RowDerivation input fanIn width q)
      (unsupported : ∀ a, (∀ q∈checks, q.holds a) → (∀ x∈p.scope, a x=word x) → False) :
      RowDerivation input fanIn width (eraseRow p word)

theorem RowDerivation.toDerivation {input : Fact A → Prop} {fanIn width : Nat} {p : Fact A}
    (proof : RowDerivation input fanIn width p) : Derivation input (max 2 fanIn) width p := by
  induction proof with
  | input source fits => exact .input source fits
  | drop word base checks small earlier unsupported ihBase ihChecks =>
    exact eraseRow_derives (le_max_left ..) ihBase word checks
      (small.trans (le_max_right ..)) ihChecks unsupported

end Pruning

theorem bounded_adaptive_pruning_incomplete (fanIn width : Nat) :
    ∃ m : Nat, ∃ f : CNF (Fin m ⊕ (Nat × Nat)),
      (∀ r∈f,r.length ≤ 3) ∧ ¬f.Satisfiable ∧
      ∀ p, RowDerivation (ClauseInputs f) fanIn width p → ∃ a, p.holds a := by
  obtain ⟨m,f,shape,noModel,barrier⟩ := bounded_reuse_incomplete (max 2 fanIn) width
  exact ⟨m,f,shape,noModel,fun p proof => barrier p proof.toDerivation⟩

end CanonicalResidual.SemanticSupport
