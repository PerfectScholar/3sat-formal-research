import ResidualColourNeighbourhoodBoundaryNAEFiveBoundaryJointDecision

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineSubsumption

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board BoardSat)

set_option maxRecDepth 20500
set_option maxHeartbeats 6200000

def difference (a : Nat → Bool) (l r : Literal Nat) : Bool := (l.eval a) ^^ (r.eval a)

def unequal (l r : Literal Nat) : AffineEquation Nat := ⟨[min l.1 r.1,max l.1 r.1],l.2 == r.2⟩

def equal (l r : Literal Nat) : AffineEquation Nat := ⟨[l.1,r.1],l.2 != r.2⟩

theorem unequal_exact (a : Nat → Bool) (l r : Literal Nat) :
    (unequal l r).Holds a ↔ difference a l r = true := by
  obtain ⟨x,b⟩ := l
  obtain ⟨y,c⟩ := r
  by_cases h : x ≤ y
  · cases b <;> cases c <;> cases hx : a x <;> cases hy : a y <;>
      simp [unequal,AffineEquation.Holds,difference,Literal.eval,Bool.add_eq_xor,hx,hy,
        Nat.min_eq_left h,Nat.max_eq_right h]
  · have rev : y ≤ x := by omega
    cases b <;> cases c <;> cases hx : a x <;> cases hy : a y <;>
      simp [unequal,AffineEquation.Holds,difference,Literal.eval,Bool.add_eq_xor,hx,hy,
        Nat.min_eq_right rev,Nat.max_eq_left rev]

theorem equal_exact (a : Nat → Bool) (l r : Literal Nat) :
    (equal l r).Holds a ↔ l.eval a = r.eval a := by
  obtain ⟨x,b⟩ := l
  obtain ⟨y,c⟩ := r
  cases b <;> cases c <;> cases hx : a x <;> cases hy : a y <;>
    simp [equal,AffineEquation.Holds,Literal.eval,Bool.add_eq_xor,hx,hy]

theorem mix_literals (a : Nat → Bool) (r : Row) :
    Mix a r ↔ (∃ l ∈ r, l.eval a = true) ∧ (∃ l ∈ r, l.eval a = false) := by
  simp [Mix,Clause.eval,List.any_eq_true,Literal.eval_complement]

theorem mix_pair (a : Nat → Bool) (l r : Literal Nat) :
    Mix a [l,r] ↔ difference a l r = true := by
  simp only [Mix,Clause.eval_cons,Clause.eval_nil,Literal.eval_complement,Bool.or_false,difference]
  generalize l.eval a = x
  generalize r.eval a = y
  cases x <;> cases y <;> decide

theorem mix_triple (a : Nat → Bool) (l m r : Literal Nat) :
    Mix a [l,m,r] ↔ (difference a l m || difference a l r) = true := by
  simp only [Mix,Clause.eval_cons,Clause.eval_nil,Literal.eval_complement,Bool.or_false,difference]
  generalize l.eval a = x
  generalize m.eval a = y
  generalize r.eval a = z
  cases x <;> cases y <;> cases z <;> decide

theorem difference_triangle (a : Nat → Bool) (l m r : Literal Nat) :
    (difference a l m ^^ difference a l r) = difference a m r := by
  cases hl : l.eval a <;> cases hm : m.eval a <;> cases hr : r.eval a <;>
    simp [difference,hl,hm,hr]

private theorem eval_add_three (l : Literal Nat) (a b c : Nat → Bool) :
    l.eval (a+b+c) = l.eval a + l.eval b + l.eval c := by
  obtain ⟨x,sign⟩ := l
  cases sign <;> cases h₁ : a x <;> cases h₂ : b x <;> cases h₃ : c x <;>
    simp [Literal.eval,Pi.add_apply,Bool.add_eq_xor,h₁,h₂,h₃]

theorem difference_add_three (l r : Literal Nat) (a b c : Nat → Bool) :
    difference (a+b+c) l r = difference a l r + difference b l r + difference c l r := by
  simp only [difference,eval_add_three,← Bool.add_eq_xor]
  abel

/-- At width three the possible nonconstant phase differences form a triangle.
Three witnesses to a missing pair consequence would sum to the constant phase. -/
theorem triangle_entails (eqs : XORSAT.System) (l m r : Literal Nat)
    (holds : ∀ a, eqs.Holds a → Mix a [l,m,r]) :
    (∀ a, eqs.Holds a → (unequal l m).Holds a) ∨
      (∀ a, eqs.Holds a → (unequal l r).Holds a) ∨
      (∀ a, eqs.Holds a → (unequal m r).Holds a) := by
  classical
  by_contra! missing
  obtain ⟨⟨a,ha,ma⟩,⟨b,hb,mb⟩,⟨c,hc,mc⟩⟩ := missing
  have a0 : difference a l m = false := Bool.eq_false_of_not_eq_true (fun yes => ma ((unequal_exact ..).mpr yes))
  have b0 : difference b l r = false := Bool.eq_false_of_not_eq_true (fun yes => mb ((unequal_exact ..).mpr yes))
  have c0 : difference c m r = false := Bool.eq_false_of_not_eq_true (fun yes => mc ((unequal_exact ..).mpr yes))
  have ar : difference a l r = true := by simpa [a0] using (mix_triple ..).mp (holds a ha)
  have bm : difference b l m = true := by simpa [b0] using (mix_triple ..).mp (holds b hb)
  have cmr : difference c l m = true ∧ difference c l r = true := by
    have valid := (mix_triple ..).mp (holds c hc)
    have shared := difference_triangle c l m r
    cases hm : difference c l m <;> cases hr : difference c l r <;> simp_all
  have sum : eqs.Holds (a+b+c) :=
    (isPolymorphism_parity_iff.mp eqs.isPolymorphism_parity) a ha b hb c hc
  have witness := (mix_triple ..).mp (holds (a+b+c) sum)
  rw [difference_add_three,difference_add_three,a0,b0,ar,bm,cmr.1,cmr.2] at witness
  contradiction

def pairs (r : Row) : XORSAT.System :=
  match r with
  | [l,m,r] => [unequal l m,unequal l r,unequal m r]
  | [l,m] => [unequal l m]
  | _ => []

theorem pairs_count (r : Row) : (pairs r).length ≤ 3 := by
  obtain _ | ⟨l,_ | ⟨m,_ | ⟨r,_ | ⟨s,tail⟩⟩⟩⟩ := r <;> simp [pairs]

theorem short_entails_exact (eqs : XORSAT.System) (r : Row) (short : r.length ≤ 3)
    (live : XORSAT.Satisfiable eqs) :
    (∀ a, eqs.Holds a → Mix a r) ↔
      ∃ e ∈ pairs r, ∀ a, eqs.Holds a → e.Holds a := by
  rcases r with _ | ⟨l,_ | ⟨m,_ | ⟨r,tail⟩⟩⟩
  · obtain ⟨a,model⟩ := live
    exact iff_of_false (fun h => by simpa [Mix] using h a model) (by simp [pairs])
  · obtain ⟨a,model⟩ := live
    refine iff_of_false (fun h => ?_) (by simp [pairs])
    obtain ⟨⟨x,hx,yes⟩,⟨y,hy,no⟩⟩ := (mix_literals ..).mp (h a model)
    rw [List.mem_singleton.mp hx] at yes
    rw [List.mem_singleton.mp hy,yes] at no
    contradiction
  · simp only [pairs,List.mem_singleton]
    constructor
    · intro model
      exact ⟨unequal l m,rfl,fun a good => (unequal_exact ..).mpr ((mix_pair ..).mp (model a good))⟩
    · rintro ⟨e,rfl,known⟩ a good
      exact (mix_pair ..).mpr ((unequal_exact ..).mp (known a good))
  · have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at short; omega)
    subst tail
    constructor
    · intro model
      rcases triangle_entails eqs l m r model with first | second | third
      · exact ⟨unequal l m,by simp [pairs],first⟩
      · exact ⟨unequal l r,by simp [pairs],second⟩
      · exact ⟨unequal m r,by simp [pairs],third⟩
    · rintro ⟨e,listed,fact⟩ a model
      simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at listed
      apply (mix_triple ..).mpr
      rcases listed with rfl | rfl | rfl
      · simp [(unequal_exact ..).mp (fact a model)]
      · simp [(unequal_exact ..).mp (fact a model)]
      · rw [Bool.or_eq_true]
        by_contra! none
        have clash := difference_triangle a l m r
        simp [Bool.eq_false_of_not_eq_true none.1,Bool.eq_false_of_not_eq_true none.2,
          (unequal_exact ..).mp (fact a model)] at clash

def denial (r : Row) : XORSAT.System := r.tail.map (equal (r.headD (0,false)))

theorem denial_exact (a : Nat → Bool) (r : Row) :
    (denial r).Holds a ↔ ¬ Mix a r := by
  cases r with
  | nil => simp [denial,AffineSystem.Holds,mix_literals]
  | cons l rest =>
    simp only [denial,List.tail_cons,List.headD_cons,AffineSystem.Holds,List.forall_mem_map,equal_exact]
    constructor
    · intro same mixed
      obtain ⟨⟨u,hu,yes⟩,⟨v,hv,no⟩⟩ := (mix_literals ..).mp mixed
      have eval (k : Literal Nat) (used : k ∈ l :: rest) : k.eval a = l.eval a := by
        rcases List.mem_cons.mp used with rfl | member
        · rfl
        · exact (same k member).symm
      rw [eval u hu] at yes
      rw [eval v hv,yes] at no
      contradiction
    · intro off u used
      by_contra diff
      have yes : Mix a (l :: rest) := by
        apply (mix_literals ..).mpr
        cases hl : l.eval a <;> cases hu : u.eval a
        · exact (diff (hl.trans hu.symm)).elim
        · exact ⟨⟨u,List.mem_cons_of_mem _ used,hu⟩,⟨l,List.mem_cons_self,hl⟩⟩
        · exact ⟨⟨l,List.mem_cons_self,hl⟩,⟨u,List.mem_cons_of_mem _ used,hu⟩⟩
        · exact (diff (hl.trans hu.symm)).elim
      exact off yes

def direct (eqs : XORSAT.System) (r : Row) : Bool := !XORSAT.solve (eqs ++ denial r)

theorem direct_exact (eqs : XORSAT.System) (r : Row) :
    direct eqs r = true ↔ ∀ a, eqs.Holds a → Mix a r := by
  have blocked : XORSAT.solve (eqs ++ denial r) = false ↔
      ¬ ∃ a, eqs.Holds a ∧ (denial r).Holds a := by
    rw [Bool.eq_false_iff]
    simpa only [XORSAT.Satisfiable,AffineSystem.Holds,List.forall_mem_append] using
      not_congr (XORSAT.solve_eq_true_iff (eqs ++ denial r))
  rw [direct,Bool.not_eq_true',blocked]
  constructor
  · intro no a good
    by_contra fails
    exact no ⟨a,good,(denial_exact ..).mpr fails⟩
  · rintro known ⟨a,good,denied⟩
    exact (denial_exact ..).mp denied (known a good)

#print axioms triangle_entails
#print axioms short_entails_exact
#print axioms denial_exact
#print axioms direct_exact

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineSubsumption
