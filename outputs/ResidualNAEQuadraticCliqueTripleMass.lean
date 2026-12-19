import ResidualNAEQuadraticCliqueTripleProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary

open Iteration (evalInteger)
open PairBoundary.Summary (eval_mass)

set_option maxHeartbeats 3300000

def xorState (s t u : State) : State := (s.1 ^^ t.1 ^^ u.1,s.2 ^^ t.2 ^^ u.2)

def xorModel (a b c : Nat → Bool) (v : Nat) : Bool := a v ^^ b v ^^ c v

private theorem xor_swap (a b c x y z : Bool) :
    ((a ^^ b ^^ c) ^^ (x ^^ y ^^ z)) = ((a ^^ x) ^^ (b ^^ y) ^^ (c ^^ z)) := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> rfl

theorem relative_xor (p : Ports) (a b c : Nat → Bool) :
    relative p (xorModel a b c) = xorState (relative p a) (relative p b) (relative p c) := by
  apply Prod.ext <;> apply xor_swap

private theorem xor_cancel_bit (a b c : Bool) : (a ^^ b ^^ (a ^^ b ^^ c)) = c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_model_cancel (a b c : Nat → Bool) : xorModel a b (xorModel a b c) = c :=
  funext (fun v => xor_cancel_bit (a v) (b v) (c v))

private theorem xor_state_cancel (s t u : State) : xorState s t (xorState s t u) = u :=
  Prod.ext (xor_cancel_bit s.1 t.1 u.1) (xor_cancel_bit s.2 t.2 u.2)

private theorem xor_eq_bit (a b c x y z : Bool) :
    ((a ^^ b ^^ c) == (x ^^ y ^^ z)) = ((a == x) ^^ (b == y) ^^ (c == z)) := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> rfl

private theorem xor_row (a b c : Bool) (w : Int) :
    |intSpin a w + intSpin b w + intSpin c w - intSpin (a ^^ b ^^ c) w| ≤ 2 * (w.natAbs : Int) := by
  rw [Int.natCast_natAbs]
  apply abs_le.mpr
  cases a <;> cases b <;> cases c <;> simp [intSpin] <;>
    rcases le_or_gt 0 w with h | h <;> simp [abs_of_nonneg,abs_of_neg,h] <;> omega

theorem xor_score_bound (xs : List Coupling) (a b c : Nat → Bool) :
    |evalInteger xs a + evalInteger xs b + evalInteger xs c - evalInteger xs (xorModel a b c)|
      ≤ 2 * (Budget.edgeMass xs : Int) := by
  induction xs with
  | nil => simp [evalInteger,Budget.edgeMass]
  | cons r rs ih =>
    have read (m : Nat → Bool) : evalInteger (r::rs) m = intSpin (m r.1.1 == m r.1.2) r.2 + evalInteger rs m := rfl
    have par : (xorModel a b c r.1.1 == xorModel a b c r.1.2) =
        ((a r.1.1 == a r.1.2) ^^ (b r.1.1 == b r.1.2) ^^ (c r.1.1 == c r.1.2)) := xor_eq_bit ..
    have ⟨lo,hi⟩ := abs_le.mp (xor_row (a r.1.1 == a r.1.2) (b r.1.1 == b r.1.2) (c r.1.1 == c r.1.2) r.2)
    have ⟨tl,th⟩ := abs_le.mp ih
    apply abs_le.mpr
    simp only [read,par,Budget.edgeMass,List.map_cons,List.sum_cons,Int.natCast_add] at *
    omega

theorem xor_score_mod_four (xs : List Coupling) (a b c : Nat → Bool) :
    (evalInteger xs a + evalInteger xs b + evalInteger xs c + evalInteger xs (xorModel a b c)) % 4 = 0 := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    have read (m : Nat → Bool) : evalInteger (r::rs) m = intSpin (m r.1.1 == m r.1.2) r.2 + evalInteger rs m := rfl
    have par : (xorModel a b c r.1.1 == xorModel a b c r.1.2) =
        ((a r.1.1 == a r.1.2) ^^ (b r.1.1 == b r.1.2) ^^ (c r.1.1 == c r.1.2)) := xor_eq_bit ..
    have row (x y z : Bool) (w : Int) :
        (intSpin x w + intSpin y w + intSpin z w + intSpin (x ^^ y ^^ z) w) % 4 = 0 := by
      cases x <;> cases y <;> cases z <;> simp [intSpin] <;> omega
    have rowMod := row (a r.1.1 == a r.1.2) (b r.1.1 == b r.1.2) (c r.1.1 == c r.1.2) r.2
    simp only [read,par]
    omega

def BoundedProfile (m : Profile) (mass : Nat) : Prop :=
  (∀ s, |read m s| ≤ (mass : Int)) ∧
    ∀ s t u, |read m s + read m t + read m u - read m (xorState s t u)| ≤ 2 * (mass : Int)

theorem conditional_profile_bound {p : Ports} {xs : List Coupling} {m : Profile}
    (minima : ∀ s, IsConditionalMinimum p s xs (read m s)) : BoundedProfile m (Budget.edgeMass xs) := by
  constructor
  · intro s
    obtain ⟨a,_,eq⟩ := (minima s).1
    rw [← eq,← Int.natCast_natAbs]
    exact_mod_cast eval_mass xs a
  · intro s t u
    let v := xorState s t u
    obtain ⟨a,sa,fa⟩ := (minima s).1
    obtain ⟨b,sb,fb⟩ := (minima t).1
    obtain ⟨c,sc,fc⟩ := (minima u).1
    obtain ⟨d,sd,fd⟩ := (minima v).1
    have low := (abs_le.mp (xor_score_bound xs a b c)).1
    have rightState : relative p (xorModel a b c) = v := by rw [relative_xor,sa,sb,sc]
    have rightCost := (minima v).2 _ rightState
    have stateThird : relative p (xorModel a b d) = u := by
      rw [relative_xor,sa,sb,sd]
      exact xor_state_cancel s t u
    have thirdCost := (minima u).2 _ stateThird
    have high := (abs_le.mp (xor_score_bound xs a b (xorModel a b d))).2
    rw [xor_model_cancel,fa,fb,fd] at high
    rw [fa,fb,fc] at low
    change |read m s + read m t + read m u - read m v| ≤ _
    apply abs_le.mpr
    omega

theorem profile_bound {clauses : Nat} {p : Ports} (ordered : Ordered p) {xs : List Coupling} {m : Profile}
    (h : profile clauses p xs = some m) : BoundedProfile m (Budget.edgeMass xs) :=
  conditional_profile_bound (profile_exact ordered h)

theorem zero_profile_bound : BoundedProfile (0,0,0,0) 0 := by
  have readZero (s : State) : read (0,0,0,0) s = 0 := by rcases s with ⟨_ | _,_ | _⟩ <;> rfl
  simp [BoundedProfile,readZero]

theorem sum_profiles_bound {α : Type} (xs : List α) (m : α → Profile) (mass : α → Nat)
    (h : ∀ x ∈ xs, BoundedProfile (m x) (mass x)) :
    BoundedProfile (sumProfiles (xs.map m)) (xs.map mass).sum := by
  induction xs with
  | nil => exact zero_profile_bound
  | cons x xs ih =>
    have front := h x List.mem_cons_self
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have readHead (s : State) : read (sumProfiles ((x::xs).map m)) s = read (m x) s + read (sumProfiles (xs.map m)) s := by
      simp only [sum_read,List.map_cons,List.sum_cons]
    constructor
    · intro s
      rw [readHead]
      have ⟨a,b⟩ := abs_le.mp (front.1 s)
      have ⟨c,d⟩ := abs_le.mp (tail.1 s)
      simp only [List.map_cons,List.sum_cons,Int.natCast_add]
      apply abs_le.mpr
      omega
    · intro s t u
      rw [readHead s,readHead t,readHead u,readHead (xorState s t u)]
      simp only [List.map_cons,List.sum_cons,Int.natCast_add]
      have ⟨a,b⟩ := abs_le.mp (front.2 s t u)
      have ⟨c,d⟩ := abs_le.mp (tail.2 s t u)
      apply abs_le.mpr
      omega

private theorem coefficient_l1 {f : Profile} {m : Nat} (h : BoundedProfile (values f) m) :
    |f.1| + |f.2.1| + |f.2.2.1| + |f.2.2.2| ≤ (m : Int) := by
  obtain ⟨c,x,y,z⟩ := f
  obtain ⟨a₀,b₀⟩ := abs_le.mp (h.1 (false,false))
  obtain ⟨a₁,b₁⟩ := abs_le.mp (h.1 (false,true))
  obtain ⟨a₂,b₂⟩ := abs_le.mp (h.1 (true,false))
  obtain ⟨a₃,b₃⟩ := abs_le.mp (h.1 (true,true))
  obtain ⟨d₀,e₀⟩ := abs_le.mp (h.2 (false,true) (true,false) (true,true))
  obtain ⟨d₁,e₁⟩ := abs_le.mp (h.2 (false,false) (true,false) (true,true))
  obtain ⟨d₂,e₂⟩ := abs_le.mp (h.2 (false,false) (false,true) (true,true))
  obtain ⟨d₃,e₃⟩ := abs_le.mp (h.2 (false,false) (false,true) (true,false))
  simp only [read,values,xorState,Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true] at *
  rcases le_or_gt 0 c with hc|hc <;> rcases le_or_gt 0 x with hx|hx <;>
    rcases le_or_gt 0 y with hy|hy <;> rcases le_or_gt 0 z with hz|hz
  all_goals first | rw [abs_of_nonneg hc] | rw [abs_of_neg hc]
  all_goals first | rw [abs_of_nonneg hx] | rw [abs_of_neg hx]
  all_goals first | rw [abs_of_nonneg hy] | rw [abs_of_neg hy]
  all_goals first | rw [abs_of_nonneg hz] | rw [abs_of_neg hz]
  all_goals omega

theorem scale_read_nonneg (m : Profile) : 0 ≤ scale m := by by_cases h : integral m = true <;> simp [scale,h]

theorem scale_read_le_two (m : Profile) : (scale m).natAbs ≤ 2 := by by_cases h : integral m = true <;> simp [scale,h]

theorem emit_mass (p : Ports) {m : Profile} {bound : Nat} (parity : UniformParity m) (h : BoundedProfile m bound) :
    Budget.mass (emit p m) ≤ (scale m).natAbs * bound := by
  let d := scale m
  let f := coefficients m
  have nonnegative : 0 ≤ d := scale_read_nonneg m
  have scaled (s : State) : read (values f) s = d * read m s := by
    change read (values (coefficients m)) s = _
    rw [coefficients_values m parity]
    rcases s with ⟨_ | _,_ | _⟩ <;> rfl
  have cast : ((d.natAbs * bound : Nat) : Int) = d * (bound : Int) := by
    rw [Int.natCast_mul,Int.natCast_natAbs,abs_of_nonneg nonnegative]
  have window : BoundedProfile (values f) (d.natAbs * bound) := by
    constructor
    · intro s
      rw [scaled,abs_mul,abs_of_nonneg nonnegative,cast]
      exact mul_le_mul_of_nonneg_left (h.1 s) nonnegative
    · intro s t u
      simp only [scaled,← mul_add,← mul_sub]
      rw [abs_mul,abs_of_nonneg nonnegative,cast,mul_left_comm 2 d]
      exact mul_le_mul_of_nonneg_left (h.2 s t u) nonnegative
  have l1 := coefficient_l1 window
  change f.1.natAbs + (f.2.1.natAbs + (f.2.2.1.natAbs + (f.2.2.2.natAbs + 0))) ≤ d.natAbs * bound
  apply Int.ofNat_le.mp
  simp only [Nat.add_zero,Int.natCast_add,Int.natCast_natAbs]
  rw [← add_assoc,← add_assoc]
  exact l1

#print axioms xor_score_bound
#print axioms xor_score_mod_four
#print axioms conditional_profile_bound
#print axioms sum_profiles_bound
#print axioms emit_mass

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary
