import ResidualNAEQuadraticCliquePairBoundaryEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PairBoundary.Summary

open Iteration (evalInteger)

set_option maxHeartbeats 2500000

def encodeMinima (p : Key) (u v : Int) : Energy := ((u+v)/2,[(p,(u-v)/2)])

def patch (clauses : Nat) (p : Key) (xs : List Coupling) : Energy :=
  match localCost clauses p false xs, localCost clauses p true xs with
  | some u, some v => encodeMinima p u v
  | _, _ => (0,xs)

def score (e : Energy) (a : Nat → Bool) : Int := e.1 + evalInteger e.2 a

theorem eval_parity (xs : List Coupling) (a b : Nat → Bool) : evalInteger xs a % 2 = evalInteger xs b % 2 := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    change (intSpin (a r.1.1 == a r.1.2) r.2 + evalInteger rs a) % 2 =
      (intSpin (b r.1.1 == b r.1.2) r.2 + evalInteger rs b) % 2
    cases (a r.1.1 == a r.1.2) <;> cases (b r.1.1 == b r.1.2) <;> simp only [intSpin,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem eval_mass (xs : List Coupling) (a : Nat → Bool) : (evalInteger xs a).natAbs ≤ Budget.edgeMass xs := by
  induction xs with
  | nil => simp [evalInteger,Budget.edgeMass]
  | cons r rs ih =>
    let z := intSpin (a r.1.1 == a r.1.2) r.2
    have row : z.natAbs = r.2.natAbs := by
      cases h : (a r.1.1 == a r.1.2) <;>
        simp only [z,intSpin,h,Bool.false_eq_true,ite_false,ite_true,Int.natAbs_neg]
    change (z + evalInteger rs a).natAbs ≤ r.2.natAbs + Budget.edgeMass rs
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add row.le ih)

private theorem halves {u v : Int} (parity : u % 2 = v % 2) :
    (u+v)/2 + (u-v)/2 = u ∧ (u+v)/2 - (u-v)/2 = v := by omega

theorem encode_score (p : Key) (a : Nat → Bool) {u v : Int} (parity : u % 2 = v % 2) :
    score (encodeMinima p u v) a = if relative p a then v else u := by
  have read := halves parity
  have bits (x y : Bool) : (u+v)/2 + intSpin (x == y) ((u-v)/2) = if x ^^ y then v else u := by
    cases x <;> cases y <;> simp [intSpin] <;> omega
  simp only [score,encodeMinima,evalInteger,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,relative]
  exact bits (a p.1) (a p.2)

private theorem encode_mass (p : Key) {u v : Int} {m : Nat} (parity : u % 2 = v % 2)
    (left : u.natAbs ≤ m) (right : v.natAbs ≤ m) : Budget.mass (encodeMinima p u v) ≤ m := by
  let c := (u+v)/2
  let w := (u-v)/2
  obtain ⟨plus,minus⟩ := halves parity
  change c + w = u at plus
  change c - w = v at minus
  have bound (z : Int) (h : z.natAbs ≤ m) : -(m : Int) ≤ z ∧ z ≤ m := by
    apply abs_le.mp
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have bu := bound u left
  have bv := bound v right
  change c.natAbs + (w.natAbs + 0) ≤ m
  apply Int.ofNat_le.mp
  simp only [Nat.add_zero,Int.natCast_add,Int.natCast_natAbs]
  rcases le_or_gt 0 c with hc | hc <;> rcases le_or_gt 0 w with hw | hw
  · rw [abs_of_nonneg hc,abs_of_nonneg hw]; omega
  · rw [abs_of_nonneg hc,abs_of_neg hw]; omega
  · rw [abs_of_neg hc,abs_of_nonneg hw]; omega
  · rw [abs_of_neg hc,abs_of_neg hw]; omega

theorem patch_values {p : Key} (apart : p.1 ≠ p.2) (clauses : Nat) (xs : List Coupling) (a : Nat → Bool) :
    score (patch clauses p xs) a ≤ evalInteger xs a ∧
      ∃ b, relative p b = relative p a ∧ evalInteger xs b = score (patch clauses p xs) a := by
  cases e₀ : localCost clauses p false xs with
  | none => exact ⟨by simp [patch,e₀,score],⟨a,rfl,by simp [patch,e₀,score]⟩⟩
  | some u =>
    cases e₁ : localCost clauses p true xs with
    | none => exact ⟨by simp [patch,e₀,e₁,score],⟨a,rfl,by simp [patch,e₀,e₁,score]⟩⟩
    | some v =>
      have same := local_cost_exact apart e₀
      have opposite := local_cost_exact apart e₁
      obtain ⟨b,rb,eb⟩ := same.1
      obtain ⟨c,rc,ec⟩ := opposite.1
      have parity := eval_parity xs b c
      rw [eb,ec] at parity
      rw [show patch clauses p xs = encodeMinima p u v by simp [patch,e₀,e₁],encode_score p a parity]
      cases h : relative p a
      · exact ⟨same.2 a h,⟨b,rb,eb⟩⟩
      · exact ⟨opposite.2 a h,⟨c,rc,ec⟩⟩

theorem patch_mass {p : Key} (apart : p.1 ≠ p.2) (clauses : Nat) (xs : List Coupling) :
    Budget.mass (patch clauses p xs) ≤ Budget.edgeMass xs := by
  cases e₀ : localCost clauses p false xs with
  | none => simp [patch,e₀,Budget.mass]
  | some u =>
    cases e₁ : localCost clauses p true xs with
    | none => simp [patch,e₀,e₁,Budget.mass]
    | some v =>
      obtain ⟨a,_,ha⟩ := (local_cost_exact apart e₀).1
      obtain ⟨b,_,hb⟩ := (local_cost_exact apart e₁).1
      have parity := eval_parity xs a b
      have uMass := eval_mass xs a
      have vMass := eval_mass xs b
      rw [ha,hb] at parity
      rw [ha] at uMass
      rw [hb] at vMass
      simpa [patch,e₀,e₁] using encode_mass p parity uMass vMass

theorem patch_rows {clauses : Nat} {p : Key} {xs : List Coupling} {r : Coupling}
    (h : r ∈ (patch clauses p xs).2) : r ∈ xs ∨ r.1 = p := by
  unfold patch at h
  split at h
  · exact Or.inr (congrArg Prod.fst (List.mem_singleton.mp h))
  · exact Or.inl h

#print axioms encode_score
#print axioms patch_values
#print axioms patch_mass

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PairBoundary.Summary
