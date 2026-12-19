import ResidualNAEQuadraticCliqueFourSelectEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary

open Iteration (evalInteger)
open TripleBoundary (xorModel xor_score_bound xor_score_mod_four)

set_option maxHeartbeats 16000000
set_option maxRecDepth 78000

def xorState (a b c : State) : State :=
  (a.1 ^^ b.1 ^^ c.1,a.2.1 ^^ b.2.1 ^^ c.2.1,a.2.2 ^^ b.2.2 ^^ c.2.2)

theorem agreement_xor (p : Ports) (a b c : Nat → Bool) :
    agreement p (xorModel a b c) = xorState (agreement p a) (agreement p b) (agreement p c) := by
  have bit (x y z u v w : Bool) :
      ((x ^^ y ^^ z) == (u ^^ v ^^ w)) = ((x == u) ^^ (y == v) ^^ (z == w)) := by
    cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> cases w <;> rfl
  simp only [agreement,xorModel,xorState,bit]

private theorem xor_cancel (a b c : Bool) : (a ^^ b ^^ (a ^^ b ^^ c)) = c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem state_cancel (s t u : State) : xorState s t (xorState s t u) = u := by
  exact Prod.ext (xor_cancel ..) (Prod.ext (xor_cancel ..) (xor_cancel ..))

private theorem model_cancel (a b c : Nat → Bool) : xorModel a b (xorModel a b c) = c :=
  funext fun v => xor_cancel (a v) (b v) (c v)

def plane (f : State → Int) (s t u : State) : Int :=
  f s + f t + f u - f (xorState s t u)

def BoundedProfile (f : State → Int) (mass : Nat) : Prop :=
  ∀ s t u, |plane f s t u| ≤ 2*(mass : Int)

theorem conditional_profile_bound {p : Ports} {xs : List Coupling} {m : Profile}
    (minima : ∀ s, IsConditionalMinimum p s xs (read m s)) : BoundedProfile (read m) (Budget.edgeMass xs) := by
  intro s t u
  let v := xorState s t u
  obtain ⟨a,sa,fa⟩ := (minima s).1
  obtain ⟨b,sb,fb⟩ := (minima t).1
  obtain ⟨c,sc,fc⟩ := (minima u).1
  obtain ⟨d,sd,fd⟩ := (minima v).1
  have low := (abs_le.mp (xor_score_bound xs a b c)).1
  have rightState : agreement p (xorModel a b c) = v := by rw [agreement_xor,sa,sb,sc]
  have rightCost := (minima v).2 _ rightState
  have thirdState : agreement p (xorModel a b d) = u := by
    rw [agreement_xor,sa,sb,sd]
    exact state_cancel s t u
  have thirdCost := (minima u).2 _ thirdState
  have high := (abs_le.mp (xor_score_bound xs a b (xorModel a b d))).2
  rw [model_cancel,fa,fb,fd] at high
  rw [fa,fb,fc] at low
  change |read m s + read m t + read m u - read m v| ≤ _
  exact abs_le.mpr ⟨by omega,by omega⟩

theorem sum_profiles_bound {α : Type} (xs : List α) (m : α → Profile) (mass : α → Nat)
    (h : ∀ x ∈ xs, BoundedProfile (read (m x)) (mass x)) :
    BoundedProfile (read (sumProfiles (xs.map m))) (xs.map mass).sum := by
  induction xs with
  | nil =>
    intro s t u
    simp [plane,sum_read]
  | cons x xs ih =>
    intro s t u
    have front := abs_le.mp (h x List.mem_cons_self s t u)
    have tail := abs_le.mp (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) s t u)
    simp only [plane,sum_read,List.map_cons,List.sum_cons,Int.natCast_add] at front tail ⊢
    exact abs_le.mpr ⟨by omega,by omega⟩

private def properMasks : List State := masks.take 7

private abbrev Code := Int × Int × Int × Int × Int × Int × Int

private def code (v : State → Int) : Code :=
  (v (false,false,false),v (true,false,false),v (false,true,false),v (false,false,true),
    v (true,true,false),v (true,false,true),v (false,true,true))

private def char (k s : State) : Int := intSpin (signBit k s) 1

private def triples : List (State × State × State) :=
  (masks.map fun s => (s,s,s)) ++ (masks.sublistsLen 3).filterMap fun
    | [s,t,u] => some (s,t,u)
    | _ => none

private def directions : List (Bool × State × State × State) :=
  triples.flatMap fun t => [(true,t),(false,t)]

private def signature (d : Bool × State × State × State) : Code :=
  code fun k => intSpin d.1 (plane (char k) d.2.1 d.2.2.1 d.2.2.2)

private def signs (a b c d e f g : Bool) : Code :=
  (intSpin a 2,intSpin b 2,intSpin c 2,intSpin d 2,intSpin e 2,intSpin f 2,intSpin g 2)

private theorem cover : ∀ a b c d e f g : Bool,
    (directions.any fun t => signature t == signs a b c d e f g) = true := by
  decide +kernel

private theorem spectrum_plane (w : State → Int) (s t u : State) :
    plane (spectrum w) s t u = (masks.map fun k => plane (char k) s t u * w k).sum := by
  have term (k s : State) : intSpin (signBit k s) (w k) = char k s * w k := by
    cases h : signBit k s <;> simp [char,intSpin,h]
  have sum_sub (xs : List State) (f g : State → Int) :
      (xs.map f).sum - (xs.map g).sum = (xs.map (fun x => f x-g x)).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons] at ih ⊢; omega
  simp only [plane,spectrum,term,← List.sum_map_add,sum_sub]
  congr 1
  apply List.map_congr_left
  intro k _
  ring

private theorem spin_mul (b : Bool) (a w : Int) : intSpin b (a*w) = intSpin b a * w := by
  cases b <;> simp [intSpin]

private theorem spin_abs (a : Int) : intSpin (decide (0 ≤ a)) 2 * a = 2*(a.natAbs : Int) := by
  rw [Int.natCast_natAbs]
  by_cases h : 0 ≤ a
  · simp [intSpin,h,abs_of_nonneg h]
  · simp [intSpin,h,abs_of_neg (lt_of_not_ge h)]

theorem coefficient_mass {w : State → Int} {mass : Nat}
    (zero : w allThree = 0) (bound : BoundedProfile (spectrum w) mass) :
    (properMasks.map fun k => (w k).natAbs).sum ≤ mass := by
  let b (k : State) := decide (0 ≤ w k)
  obtain ⟨d,_,eq⟩ := List.any_eq_true.mp (cover (b (false,false,false)) (b (true,false,false))
    (b (false,true,false)) (b (false,false,true)) (b (true,true,false)) (b (true,false,true)) (b (false,true,true)))
  have matchCode := beq_iff_eq.mp eq
  let charge (k : State) := intSpin d.1 (plane (char k) d.2.1 d.2.2.1 d.2.2.2)
  have chars (k : State) (hk : k ∈ properMasks) : charge k = intSpin (b k) 2 := by
    simp only [properMasks,masks,List.take_succ_cons,List.take_zero,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact congrArg Prod.fst matchCode
    · exact congrArg (fun q => q.2.1) matchCode
    · exact congrArg (fun q => q.2.2.1) matchCode
    · exact congrArg (fun q => q.2.2.2.1) matchCode
    · exact congrArg (fun q => q.2.2.2.2.1) matchCode
    · exact congrArg (fun q => q.2.2.2.2.2.1) matchCode
    · exact congrArg (fun q => q.2.2.2.2.2.2) matchCode
  have push (z : Bool) (xs : List Int) : intSpin z xs.sum = (xs.map (intSpin z)).sum := by
    induction xs with
    | nil => cases z <;> rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [← ih]
      cases z <;> simp [intSpin,add_comm]
  have dropLast : masks = properMasks ++ [allThree] := by decide
  have eqSum : intSpin d.1 (plane (spectrum w) d.2.1 d.2.2.1 d.2.2.2) =
      2*((properMasks.map fun k => (w k).natAbs).sum : Int) := by
    rw [spectrum_plane,push,dropLast]
    have spinZero : intSpin d.1 0 = 0 := by cases d.1 <;> rfl
    simp only [List.map_map,Function.comp_def,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,zero,mul_zero,spinZero,add_zero]
    simp only [spin_mul]
    change (properMasks.map (fun k => charge k * w k)).sum = _
    have terms : properMasks.map (fun k => charge k * w k) =
        properMasks.map (fun k => 2*((w k).natAbs : Int)) := by
      apply List.map_congr_left
      intro k hk
      rw [chars k hk]
      exact spin_abs _
    rw [terms,List.sum_map_mul_left]
    simp only [Nat.cast_list_sum,List.map_map,Function.comp_def]
  have hit := abs_le.mp (bound d.2.1 d.2.2.1 d.2.2.2)
  have inequality : intSpin d.1 (plane (spectrum w) d.2.1 d.2.2.1 d.2.2.2) ≤ 2*(mass : Int) := by
    cases d.1 <;> simp only [intSpin,Bool.false_eq_true,ite_false,ite_true] <;> omega
  rw [eqSum] at inequality
  omega

theorem emit_mass (p : Ports) {m : Profile} {mass : Nat} (parity : UniformParity m) (degree : quartic m = 0)
    (bound : BoundedProfile (read m) mass) : Budget.mass (emit p m) ≤ (scale m).natAbs * mass := by
  have zero : coefficientInt m allThree = 0 := by
    have h := coefficient_exact parity degree allThree
    change 8 * coefficientInt m allThree = scale m * quartic m at h
    rw [degree,mul_zero] at h
    omega
  have window : BoundedProfile (spectrum (coefficientInt m)) ((scale m).natAbs * mass) := by
    intro s t u
    have f := bound s t u
    have scaled : plane (spectrum (coefficientInt m)) s t u = scale m * plane (read m) s t u := by
      simp only [plane,synthesis_exact parity degree,← mul_add,← mul_sub]
    rw [scaled,abs_mul,← Int.natCast_natAbs (scale m),Int.natCast_mul]
    have upper := mul_le_mul_of_nonneg_left f (show 0 ≤ ((scale m).natAbs : Int) from Int.natCast_nonneg _)
    calc
      _ ≤ ((scale m).natAbs : Int) * (2*(mass : Int)) := upper
      _ = _ := by ring
  have h := coefficient_mass zero window
  simpa only [properMasks,masks,List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    emit,Budget.mass,Budget.edgeMass] using h

#print axioms conditional_profile_bound
#print axioms coefficient_mass
#print axioms emit_mass

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary
