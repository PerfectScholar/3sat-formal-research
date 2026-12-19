import ResidualColourNeighbourhoodBoundaryNAEFiveBoundaryAuxChain

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary

open Cslib.Logic.PL

set_option maxRecDepth 19500
set_option maxHeartbeats 4300000

abbrev TwoName (n : Nat) := Option (OneName n)

def two {n : Nat} (p : Ports n) (u v : Bool) : TwoName n → Bool := fun x => x.elim v (one p u)

def signedFull {n : Nat} (bad : Ports n) : Clause (TwoName n) :=
  (List.finRange n).map (fun i => (some (some i),!bad i))

private theorem value_matches {a b : Bool} : a = !b ↔ a + b = true := by
  cases a <;> cases b <;> decide +kernel

private theorem neg_value_matches {a b : Bool} : (!a) = !b ↔ a + b = false := by
  cases a <;> cases b <;> decide +kernel

theorem full_exact {n : Nat} (p bad : Ports n) (u v : Bool) :
    rowMix (two p u v) (signedFull bad) ↔ nonconstant (p+bad) := by
  have literal (i : Fin n) : (some (some i),!bad i) ∈ signedFull bad :=
    List.mem_map_of_mem (List.mem_finRange i)
  have pos : (signedFull bad).eval (two p u v) = true ↔ ∃ i, (p+bad) i = true := by
    rw [Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l,used,yes⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
      exact ⟨i,value_matches.mp yes⟩
    · rintro ⟨i,yes⟩
      exact ⟨_,literal i,value_matches.mpr yes⟩
  have neg : (signedFull bad).eval (fun x => !(two p u v x)) = true ↔ ∃ i, (p+bad) i = false := by
    rw [Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l,used,yes⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
      exact ⟨i,neg_value_matches.mp yes⟩
    · rintro ⟨i,yes⟩
      exact ⟨_,literal i,neg_value_matches.mpr yes⟩
  rw [rowMix,pos,neg]
  constructor
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    exact ⟨i,j,by rw [hi,hj]; decide⟩
  · rintro ⟨i,j,distinct⟩
    cases hi : (p+bad) i <;> cases hj : (p+bad) j
    · exact (distinct (hi.trans hj.symm)).elim
    · exact ⟨⟨j,hj⟩,⟨i,hi⟩⟩
    · exact ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    · exact (distinct (hi.trans hj.symm)).elim

def fiveRows (bad : Ports 5) : CNF (TwoName 5) := chain (signedFull bad) [some none,none]

private theorem full_away (bad : Ports 5) :
    ∀ x ∈ ([some none,none] : List (TwoName 5)), x ∉ (signedFull bad).map Prod.fst := by
  intro x used
  simp [signedFull,List.mem_map] at used ⊢
  rcases used with rfl | rfl <;> simp

theorem five_rows_exact (bad p : Ports 5) :
    nonconstant (p+bad) ↔ ∃ u v : Bool, (fiveRows bad).evalNAE (two p u v) = true := by
  have proj := chain_projection (signedFull bad) [some none,none] (by simp [signedFull])
    (by decide) (full_away bad) (two p false false)
  rw [← full_exact p bad false false,proj]
  constructor
  · rintro ⟨a,off,model⟩
    have same : a = two p (a (some none)) (a none) := by
      funext x
      rcases x with _ | (_ | i)
      · rfl
      · rfl
      · exact off _ (by simp)
    refine ⟨a (some none),a none,?_⟩
    exact same ▸ model
  · rintro ⟨u,v,model⟩
    refine ⟨two p u v,?_,model⟩
    rintro (_ | (_ | i)) off <;> simp [two,one] at off ⊢

theorem five_auxiliary_threshold (bad : Ports 5) :
    ((fiveRows bad).length = 3 ∧ (∀ row ∈ fiveRows bad, row.length = 3) ∧
      ∀ p : Ports 5, nonconstant (p+bad) ↔ ∃ u v : Bool, (fiveRows bad).evalNAE (two p u v) = true) ∧
    (∀ (eqs : AffineSystem (OneName 5)) (raw : CNF (OneName 5)),
      (∀ r ∈ raw, r.length ≤ 3) → ¬ RepresentsOne bad eqs raw) := by
  have size := chain_size (signedFull bad) [some none,none] (by simp [signedFull])
  exact ⟨⟨size.1,size.2,five_rows_exact bad⟩,fun _ _ small => one_aux_impossible (by decide) small⟩

#print axioms full_exact
#print axioms five_rows_exact
#print axioms five_auxiliary_threshold

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary
