import ResidualNAEQuadraticCliqueFiveMass

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary.Controls

open Iteration (evalInteger)
open scoped BigOperators

set_option maxHeartbeats 6000000

private def toy (s : Pins) : Int := quadratic (-1) (fun _ => 1) s

private def xorPins (a b c : Pins) : Pins := fun i => a i ^^ b i ^^ c i

private def separated (a : Pins) (e : Port × Port) : Int :=
  if a e.1 == a e.2 then 0 else 1

private def cut (a : Pins) : Int := ∑ e ∈ pairs, separated a e

private theorem cut_six_patterns : ∀ x y z u v : Bool, cut ![x,y,z,u,v] ≤ 6 := by
  decide +kernel

private theorem cut_six (a : Pins) : cut a ≤ 6 := by
  have eta : a = ![a 0,a 1,a 2,a 3,a 4] := by funext i; fin_cases i <;> rfl
  rw [eta]
  exact cut_six_patterns ..

private theorem xor_agrees (a b c : Pins) (e : Port × Port) :
    (xorPins a b c e.1 == xorPins a b c e.2) =
      ((a e.1 == a e.2) ^^ (b e.1 == b e.2) ^^ (c e.1 == c e.2)) := by
  unfold xorPins
  cases a e.1 <;> cases a e.2 <;> cases b e.1 <;> cases b e.2 <;> cases c e.1 <;> cases c e.2 <;> rfl

private def majority (a b c : Pins) (e : Port × Port) : Int :=
  if 2 ≤ separated a e + separated b e + separated c e then 1 else 0

private theorem majority_count (a b c : Pins) : (∑ e ∈ pairs, majority a b c e) ≤ 9 := by
  have every (e : Port × Port) : 2*majority a b c e ≤ separated a e + separated b e + separated c e := by
    unfold majority separated
    cases (a e.1 == a e.2) <;> cases (b e.1 == b e.2) <;> cases (c e.1 == c e.2) <;> decide
  have h := Finset.sum_le_sum (s := pairs) (fun e _ => every e)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at h
  change 2*(∑ e ∈ pairs, majority a b c e) ≤ cut a + cut b + cut c at h
  have ha := cut_six a
  have hb := cut_six b
  have hc := cut_six c
  omega

theorem toy_passes_xor_tests (a b c : Pins) :
    |toy a + toy b + toy c - toy (xorPins a b c)| ≤ 18 := by
  have row (e : Port × Port) :
      intSpin (a e.1 == a e.2) 1 + intSpin (b e.1 == b e.2) 1 + intSpin (c e.1 == c e.2) 1 -
        intSpin (xorPins a b c e.1 == xorPins a b c e.2) 1 = 2-4*majority a b c e := by
    rw [xor_agrees]
    unfold majority separated
    cases (a e.1 == a e.2) <;> cases (b e.1 == b e.2) <;> cases (c e.1 == c e.2) <;> decide
  have h : toy a + toy b + toy c - toy (xorPins a b c) = 18-4*(∑ e ∈ pairs, majority a b c e) := by
    have fold :
        (∑ e ∈ pairs, intSpin (a e.1 == a e.2) 1) + (∑ e ∈ pairs, intSpin (b e.1 == b e.2) 1) +
          (∑ e ∈ pairs, intSpin (c e.1 == c e.2) 1) - (∑ e ∈ pairs, intSpin (xorPins a b c e.1 == xorPins a b c e.2) 1) =
            (∑ e ∈ pairs, ((2 : Int)-4*majority a b c e)) := by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun e _ => row e)
    have size : pairs.card = 10 := by decide
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,size,nsmul_eq_mul] at fold
    change (-1 + (∑ e ∈ pairs, intSpin (a e.1 == a e.2) 1)) +
      (-1 + (∑ e ∈ pairs, intSpin (b e.1 == b e.2) 1)) +
      (-1 + (∑ e ∈ pairs, intSpin (c e.1 == c e.2) 1)) -
      (-1 + (∑ e ∈ pairs, intSpin (xorPins a b c e.1 == xorPins a b c e.2) 1)) = _
    omega
  have nonneg : 0 ≤ ∑ e ∈ pairs, majority a b c e := Finset.sum_nonneg (fun e _ => by unfold majority; split <;> omega)
  have bound := majority_count a b c
  rw [h]
  exact abs_le.mpr ⟨by omega,by omega⟩

theorem toy_not_realized_with_mass_nine {p : Ports} (distinct : Function.Injective p) (xs : List Coupling)
    (cap : Budget.edgeMass xs ≤ 9) : ¬ ∀ s, IsConditionalMinimum p s xs (toy s) := by
  intro minima
  have h := conditional_quadratic_mass (d := 1) (c := -1) (w := fun _ => 1) distinct (by decide)
    minima (fun s => by rw [one_mul]; rfl)
  have lhs : (-1 : Int).natAbs + (∑ _ ∈ pairs, (1 : Int).natAbs) = 11 := by decide
  have unit : (1 : Int).natAbs = 1 := rfl
  rw [lhs,unit,one_mul] at h
  omega

private def signal (w : Port → Int) (s : Pins) : Int :=
  intSpin (!s 0) (w 0) + intSpin (!s 1) (w 1) + intSpin (!s 2) (w 2) +
    intSpin (!s 3) (w 3) + intSpin (!s 4) (w 4)

private def star (v : Nat) (w : Port → Int) : List Coupling :=
  [((0,v),w 0),((1,v),w 1),((2,v),w 2),((3,v),w 3),((4,v),w 4)]

private def left : Port → Int := ![-1,1,4,2,-1]
private def right : Port → Int := ![-1,1,-1,1,-1]
private def names (i : Port) : Nat := i.val
private def graph : List Coupling := star 5 left ++ star 6 right

private def fixture (s : Pins) : Int := -|(signal left s)| - |(signal right s)|

private def thirdSlice (f : Pins → Int) : Int :=
  f ![false,false,false,false,false] - f ![false,true,false,false,false] -
    f ![false,false,true,false,false] - f ![false,false,false,true,false] +
    f ![false,true,true,false,false] + f ![false,true,false,true,false] +
    f ![false,false,true,true,false] - f ![false,true,true,true,false]

theorem fixture_cancellation :
    thirdSlice (fun s => -|signal left s|) = -2 ∧
    thirdSlice (fun s => -|signal right s|) = 2 ∧ thirdSlice fixture = 0 := by
  decide +kernel

private theorem star_eval (v : Nat) (w : Port → Int) (a : Nat → Bool) :
    evalInteger (star v w) a = intSpin (!a v) (signal w (fun i => a i.val)) := by
  have row (x y : Bool) (w : Int) : intSpin (x == y) w = intSpin (!y) (intSpin (!x) w) := by
    cases x <;> cases y <;> simp [intSpin]
  simp only [star,evalInteger,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,row,signal]
  cases a v <;> simp [intSpin] <;> ring

private theorem graph_eval (a : Nat → Bool) :
    evalInteger graph a = intSpin (!a 5) (signal left (fun i => a i.val)) +
      intSpin (!a 6) (signal right (fun i => a i.val)) := by
  rw [graph,TripleBoundary.eval_append,star_eval,star_eval]

theorem fixture_minimum (s : Pins) : IsConditionalMinimum names s graph (fixture s) := by
  let a (v : Nat) := if h : v < 5 then s ⟨v,h⟩ else
    if v = 5 then decide (0 ≤ signal left s) else decide (0 ≤ signal right s)
  have pins (i : Port) : a (names i) = s i := by simp [a,names,i.isLt]
  have aEq : (fun i : Port => a i.val) = s := funext pins
  have a5 : a 5 = decide (0 ≤ signal left s) := by simp [a]
  have a6 : a 6 = decide (0 ≤ signal right s) := by simp [a]
  have best (x : Int) : intSpin (!(decide (0 ≤ x))) x = -|x| := by
    by_cases h : 0 ≤ x
    · simp [intSpin,h,abs_of_nonneg h]
    · simp [intSpin,h,abs_of_neg (lt_of_not_ge h)]
  refine ⟨⟨a,pins,?_⟩,?_⟩
  · rw [graph_eval,aEq,a5,a6,best,best]
    simp [fixture,sub_eq_add_neg]
  · intro b hb
    have bEq : (fun i : Port => b i.val) = s := funext hb
    have lower (x : Int) (v : Bool) : -|x| ≤ intSpin v x := by
      cases v <;> simp only [intSpin,Bool.false_eq_true,ite_false,ite_true]
      · exact neg_le_neg (le_abs_self x)
      · exact neg_abs_le x
    rw [graph_eval,bEq]
    have h := add_le_add (lower (signal left s) (!b 5)) (lower (signal right s) (!b 6))
    simpa [fixture] using h

private def weights (e : Port × Port) : Int :=
  match e.1.val,e.2.val with
  | 0,1 | 0,2 | 0,3 | 1,4 | 2,4 | 3,4 => 1
  | 0,4 | 1,2 | 1,3 => -1
  | 2,3 => -3
  | _,_ => 0

private theorem fit_patterns : ∀ a b c d e : Bool,
    quadratic (-12) weights ![a,b,c,d,e] = 2*fixture ![a,b,c,d,e] := by
  decide +kernel

theorem fixture_fit (s : Pins) : quadratic (-12) weights s = 2*fixture s := by
  have eta : s = ![s 0,s 1,s 2,s 3,s 4] := by funext i; fin_cases i <;> rfl
  rw [eta]
  exact fit_patterns ..

theorem fixture_mass : (-12 : Int).natAbs + (∑ e ∈ pairs, (weights e).natAbs) = 24 ∧
    Budget.edgeMass graph = 14 := by decide +kernel

#eval ((-12 : Int).natAbs + (∑ e ∈ pairs, (weights e).natAbs),Budget.edgeMass graph)

#print axioms toy_passes_xor_tests
#print axioms toy_not_realized_with_mass_nine
#print axioms fixture_minimum
#print axioms fixture_cancellation
#print axioms fixture_fit
#print axioms fixture_mass

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary.Controls
