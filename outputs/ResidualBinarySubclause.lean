import ResidualTerminalCertificates

namespace CanonicalResidual.BinarySubclause

open Cslib.Logic.PL

def Entails (f : CNF Nat) (r : Clause Nat) : Prop := ∀ a : Nat → Bool, f.eval a = true → r.eval a = true

def CanFalsify (f : CNF Nat) (r : Clause Nat) : Prop := ∃ a : Nat → Bool, f.eval a = true ∧ r.eval a = false

theorem canFalsify_iff_not_entails (f : CNF Nat) (r : Clause Nat) : CanFalsify f r ↔ ¬ Entails f r := by
  constructor
  · rintro ⟨a,good,bad⟩ all
    exact Bool.false_ne_true (bad.symm.trans (all a good))
  · intro notAll
    classical
    by_contra no
    apply notAll
    intro a good
    cases value : r.eval a
    · exact (no ⟨a,good,value⟩).elim
    · rfl

private theorem misses {r : Clause Nat} {a : Nat → Bool} (bad : r.eval a = false) {l : Literal Nat} (hl : l ∈ r) :
    l.eval a = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact Bool.false_ne_true (bad.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [Literal.eval] using yes⟩))

private theorem majority_misses (l : Literal Nat) (a b c : Nat → Bool)
    (twice : (l.eval a = false ∧ l.eval b = false) ∨ (l.eval a = false ∧ l.eval c = false) ∨
      (l.eval b = false ∧ l.eval c = false)) : l.eval (TerminalCertificate.majorityOf a b c) = false := by
  obtain ⟨v,p⟩ := l
  cases p <;> cases x : a v <;> cases y : b v <;> cases z : c v <;>
    simp [Literal.eval,TerminalCertificate.majorityOf,BoundaryStates.majority,x,y,z] at twice ⊢

theorem falsify_of_pairs (f : CNF Nat) (binary : ∀ r ∈ f, r.length ≤ 2) (r : Clause Nat)
    (pairs : ∀ q : Clause Nat, q.length ≤ 2 → q ⊆ r → CanFalsify f q) : CanFalsify f r := by
  have aux (n : Nat) : ∀ r : Clause Nat, r.length ≤ n →
      (∀ q : Clause Nat, q.length ≤ 2 → q ⊆ r → CanFalsify f q) → CanFalsify f r := by
    induction n with
    | zero =>
      intro r cap pairs
      have nil : r = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp cap)
      subst r
      exact pairs [] (by simp) (fun _ h => h)
    | succ n ih =>
      intro r cap pairs
      rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩
      · exact pairs [] (by simp) (fun _ h => h)
      · exact pairs [x] (by simp) (fun _ h => h)
      · exact pairs [x,y] (by simp) (fun _ h => h)
      · let r₁ := y::z::tail
        let r₂ := x::z::tail
        let r₃ := x::y::tail
        have sub₁ : r₁ ⊆ x::y::z::tail := fun _ h => List.mem_cons_of_mem _ h
        have sub₂ : r₂ ⊆ x::y::z::tail := by
          intro l hl
          simp only [r₂,List.mem_cons] at hl ⊢
          exact hl.imp id Or.inr
        have sub₃ : r₃ ⊆ x::y::z::tail := by
          intro l hl
          simp only [r₃,List.mem_cons] at hl ⊢
          exact hl.imp id (fun h => h.imp id Or.inr)
        obtain ⟨a,ag,ab⟩ := ih r₁ (by simp only [r₁,List.length_cons] at *; omega)
          (fun q n h => pairs q n (fun _ hm => sub₁ (h hm)))
        obtain ⟨b,bg,bb⟩ := ih r₂ (by simp only [r₂,List.length_cons] at *; omega)
          (fun q n h => pairs q n (fun _ hm => sub₂ (h hm)))
        obtain ⟨c,cg,cb⟩ := ih r₃ (by simp only [r₃,List.length_cons] at *; omega)
          (fun q n h => pairs q n (fun _ hm => sub₃ (h hm)))
        refine ⟨TerminalCertificate.majorityOf a b c,BinaryCoreSummary.widthTwo_majority f binary a b c ag bg cg,?_⟩
        apply Bool.eq_false_iff.mpr
        intro yes
        obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp yes
        have twice : (l.eval a = false ∧ l.eval b = false) ∨ (l.eval a = false ∧ l.eval c = false) ∨
            (l.eval b = false ∧ l.eval c = false) := by
          simp only [List.mem_cons] at hl
          rcases hl with rfl | rfl | rfl | used
          · exact Or.inr (Or.inr ⟨misses bb (by simp [r₂]),misses cb (by simp [r₃])⟩)
          · exact Or.inr (Or.inl ⟨misses ab (by simp [r₁]),misses cb (by simp [r₃])⟩)
          · exact Or.inl ⟨misses ab (by simp [r₁]),misses bb (by simp [r₂])⟩
          · exact Or.inl ⟨misses ab (by simp [r₁,used]),misses bb (by simp [r₂,used])⟩
        exact Bool.false_ne_true ((majority_misses l a b c twice).symm.trans (by simpa [Literal.eval] using good))
  exact aux r.length r le_rfl pairs

theorem entailment_has_binary_subclause {f : CNF Nat} (binary : ∀ r ∈ f, r.length ≤ 2) (r : Clause Nat) :
    Entails f r ↔ ∃ q : Clause Nat, q.length ≤ 2 ∧ q ⊆ r ∧ Entails f q := by
  constructor
  · intro entails
    classical
    by_contra no
    have witness := falsify_of_pairs f binary r (fun q width sub =>
      (canFalsify_iff_not_entails f q).mpr (fun h => no ⟨q,width,sub,h⟩))
    exact (canFalsify_iff_not_entails f r).mp witness entails
  · rintro ⟨q,_,sub,h⟩ a model
    obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp (h a model)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub hl,good⟩

end CanonicalResidual.BinarySubclause

#print axioms CanonicalResidual.BinarySubclause.entailment_has_binary_subclause
