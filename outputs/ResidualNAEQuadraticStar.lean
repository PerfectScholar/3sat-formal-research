import ResidualSignedTwoSlackBarrier

/-! Exact minimization over an Ising star, and the first obstruction to pairwise closure. -/
namespace CanonicalResidual.NAE.QuadraticStar

open Cslib.Logic.PL

set_option maxHeartbeats 850000

def spin (b : Bool) : ℚ := if b then 1 else -1

theorem spin_complement (b : Bool) : spin (!b) = -spin b := by cases b <;> norm_num [spin]

theorem spin_sq (b : Bool) : spin b * spin b = 1 := by cases b <;> norm_num [spin]

def star (a b c d : ℚ) (x y z w : Bool) : ℚ :=
  |a * spin x + b * spin y + c * spin z + d * spin w|

theorem star_min (a b c d : ℚ) (x y z w : Bool) :
    min (spin false * (a * spin x + b * spin y + c * spin z + d * spin w))
        (spin true * (a * spin x + b * spin y + c * spin z + d * spin w)) =
      -star a b c d x y z w := by
  let q := a * spin x + b * spin y + c * spin z + d * spin w
  change min (-1*q) (1*q) = -|q|
  rw [neg_one_mul,one_mul]
  by_cases h : 0 ≤ q
  · rw [abs_of_nonneg h,min_eq_left (by linarith)]
  · rw [abs_of_neg (lt_of_not_ge h),min_eq_right (by linarith),neg_neg]

structure Quadratic where
  constant : ℚ
  xy : ℚ
  xz : ℚ
  xw : ℚ
  yz : ℚ
  yw : ℚ
  zw : ℚ
  deriving Repr

def Quadratic.eval (q : Quadratic) (x y z w : Bool) : ℚ :=
  q.constant + q.xy * spin x * spin y + q.xz * spin x * spin z + q.xw * spin x * spin w
    + q.yz * spin y * spin z + q.yw * spin y * spin w + q.zw * spin z * spin w

def degreeThree (a b c : ℚ) : Quadratic :=
  let r := |a+b+c|
  let s := |a+b-c|
  let t := |a-b+c|
  let u := |a-b-c|
  ⟨(r+s+t+u)/4,(r+s-t-u)/4,(r-s+t-u)/4,0,(r-s-t+u)/4,0,0⟩

theorem degreeThree_exact (a b c : ℚ) (x y z w : Bool) :
    (degreeThree a b c).eval x y z w = star a b c 0 x y z w := by
  have abs_opposite {p q : ℚ} (h : q = -p) : |p| = |q| := by rw [h,abs_neg]
  cases x <;> cases y <;> cases z <;>
    simp [Quadratic.eval,degreeThree,star,spin] <;> ring_nf
  all_goals
    exact abs_opposite (by ring)

def dominant (a b c d : ℚ) : Bool := decide (|b| + |c| + |d| ≤ |a|)

def dominantShape (a b c d : ℚ) : Quadratic :=
  if a < 0 then ⟨-a,-b,-c,-d,0,0,0⟩ else ⟨a,b,c,d,0,0,0⟩

private theorem abs_mul_spin (a : ℚ) (x : Bool) : |a * spin x| = |a| := by
  cases x <;> simp [spin]

private theorem signed_margin (a b c d : ℚ) (x y z w : Bool)
    (h : |b| + |c| + |d| ≤ a) :
    0 ≤ spin x * (a * spin x + b * spin y + c * spin z + d * spin w) := by
  have bound (k : ℚ) (s : Bool) : -|k| ≤ spin x * (k * spin s) := by
    have h := neg_abs_le (spin x * (k * spin s))
    rw [abs_mul,show |spin x| = 1 by cases x <;> norm_num [spin],one_mul,abs_mul_spin] at h
    exact h
  calc
    0 ≤ a + spin x * (b * spin y) + spin x * (c * spin z) + spin x * (d * spin w) :=
      by linarith [bound b y,bound c z,bound d w]
    _ = spin x * (a * spin x + b * spin y + c * spin z + d * spin w) := by
      rw [mul_add,mul_add,mul_add]
      congr 3
      rw [mul_left_comm,spin_sq,mul_one]

private theorem abs_margin (a b c d : ℚ) (x y z w : Bool)
    (h : |b| + |c| + |d| ≤ a) :
    |a * spin x + b * spin y + c * spin z + d * spin w| =
      spin x * (a * spin x + b * spin y + c * spin z + d * spin w) := by
  let e := a * spin x + b * spin y + c * spin z + d * spin w
  have s : 0 ≤ spin x * e := signed_margin a b c d x y z w h
  have unit : |spin x| = 1 := by cases x <;> norm_num [spin]
  change |e| = spin x * e
  rw [← abs_of_nonneg s,abs_mul,unit,one_mul]

theorem dominant_exact (a b c d : ℚ) (x y z w : Bool) (h : dominant a b c d = true) :
    (dominantShape a b c d).eval x y z w = star a b c d x y z w := by
  simp only [dominant,decide_eq_true_eq] at h
  by_cases neg : a < 0
  · have boundary : |(-b)| + |(-c)| + |(-d)| ≤ -a := by
      simpa only [abs_of_neg neg,abs_neg] using h
    have same : star a b c d x y z w = star (-a) (-b) (-c) (-d) x y z w := by
      unfold star
      rw [show -a * spin x + -b * spin y + -c * spin z + -d * spin w =
        -(a * spin x + b * spin y + c * spin z + d * spin w) by ring,abs_neg]
    rw [same,star,abs_margin _ _ _ _ _ _ _ _ boundary]
    simp only [dominantShape,ite_eq_left neg,Quadratic.eval,zero_mul,add_zero]
    linear_combination (-a) * (spin_sq x).symm
  · have boundary : |b| + |c| + |d| ≤ a := by simpa only [abs_of_nonneg (le_of_not_gt neg)] using h
    rw [star,abs_margin _ _ _ _ _ _ _ _ boundary]
    simp only [dominantShape,ite_eq_right neg,Quadratic.eval,zero_mul,add_zero]
    linear_combination a * (spin_sq x).symm

def quartic (f : Bool → Bool → Bool → Bool → ℚ) : ℚ :=
  f true true true true - f true true true false - f true true false true + f true true false false
    - f true false true true + f true false true false + f true false false true - f true false false false

theorem quartic_quadratic (q : Quadratic) : quartic q.eval = 0 := by
  unfold quartic Quadratic.eval spin
  norm_num
  ring

private theorem abs_excess (x : ℚ) : |x| = x + 2 * max 0 (-x) := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h,max_eq_left (by linarith)]
    ring
  · rw [abs_of_neg (lt_of_not_ge h),max_eq_right (by linarith)]
    ring

theorem quartic_star {a b c d : ℚ} (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 0 ≤ d) :
    quartic (star a b c d) = 2 * (max 0 (b+c-d-a) - max 0 (b+c+d-a)) := by
  unfold quartic star
  simp only [spin,Bool.false_eq_true,ite_true,ite_false,mul_one,mul_neg,← sub_eq_add_neg]
  rw [abs_of_nonneg (show 0 ≤ a+b+c+d by linarith),
    abs_of_nonneg (show 0 ≤ a+b+c-d by linarith),
    abs_of_nonneg (show 0 ≤ a+b-c+d by linarith),
    abs_of_nonneg (show 0 ≤ a+b-c-d by linarith),
    abs_of_nonneg (show 0 ≤ a-b+c+d by linarith),
    abs_of_nonneg (show 0 ≤ a-b+c-d by linarith),
    abs_excess (a-b-c+d),abs_excess (a-b-c-d)]
  rw [show -(a-b-c+d) = b+c-d-a by ring,show -(a-b-c-d) = b+c+d-a by ring]
  ring

theorem exact_quadratic_iff {a b c d : ℚ} (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 0 ≤ d) :
    (∃ q : Quadratic, ∀ x y z w, q.eval x y z w = star a b c d x y z w) ↔
      d = 0 ∨ b+c+d ≤ a := by
  constructor
  · rintro ⟨q,exactly⟩
    by_contra h
    push Not at h
    have eq : q.eval = star a b c d := by funext x y z w; exact exactly x y z w
    have hz := quartic_quadratic q
    rw [eq,quartic_star hab hbc hcd hd] at hz
    have deficit : 0 < b+c+d-a := by linarith only [h.2]
    have strict : max 0 (b+c-d-a) < max 0 (b+c+d-a) := by
      rw [max_eq_right deficit.le,max_lt_iff]
      refine ⟨deficit,?_⟩
      have pos : 0 < d := lt_of_le_of_ne hd (Ne.symm h.1)
      linarith
    linarith
  · rintro (rfl | wide)
    · exact ⟨degreeThree a b c,degreeThree_exact a b c⟩
    · have yes : dominant a b c d = true := by
        have cd : 0 ≤ c := hd.trans hcd
        have bd : 0 ≤ b := cd.trans hbc
        have ad : 0 ≤ a := bd.trans hab
        simpa [dominant,abs_of_nonneg ad,abs_of_nonneg bd,abs_of_nonneg cd,abs_of_nonneg hd] using wide
      exact ⟨dominantShape a b c d,fun x y z w => dominant_exact a b c d x y z w yes⟩

def phase (a : ℚ) : ℚ := if a < 0 then -1 else 1

def twist (a : ℚ) (x : Bool) : Bool := if a < 0 then !x else x

theorem spin_twist (a : ℚ) (x : Bool) : spin (twist a x) = phase a * spin x := by
  by_cases neg : a < 0 <;> simp [twist,phase,neg,spin_complement]

private theorem weight_twist (a : ℚ) (x : Bool) : a * spin (twist a x) = |a| * spin x := by
  rw [spin_twist,← mul_assoc]
  by_cases neg : a < 0
  · simp [phase,neg,abs_of_neg neg]
  · simp [phase,neg,abs_of_nonneg (le_of_not_gt neg)]

def Quadratic.twist (q : Quadratic) (a b c d : ℚ) : Quadratic :=
  ⟨q.constant,q.xy * phase a * phase b,q.xz * phase a * phase c,q.xw * phase a * phase d,
    q.yz * phase b * phase c,q.yw * phase b * phase d,q.zw * phase c * phase d⟩

private theorem twist_eval (q : Quadratic) (a b c d : ℚ) (x y z w : Bool) :
    (q.twist a b c d).eval x y z w = q.eval (twist a x) (twist b y) (twist c z) (twist d w) := by
  simp only [Quadratic.eval,Quadratic.twist,spin_twist]
  ring

theorem signed_exact_quadratic_iff {a b c d : ℚ} (hab : |b| ≤ |a|) (hbc : |c| ≤ |b|) (hcd : |d| ≤ |c|) :
    (∃ q : Quadratic, ∀ x y z w, q.eval x y z w = star a b c d x y z w) ↔
      d = 0 ∨ |b|+|c|+|d| ≤ |a| := by
  constructor
  · rintro ⟨q,eq⟩
    have repr : ∃ p : Quadratic, ∀ x y z w, p.eval x y z w = star |a| |b| |c| |d| x y z w := by
      refine ⟨q.twist a b c d,fun x y z w => ?_⟩
      rw [twist_eval,eq,star,weight_twist,weight_twist,weight_twist,weight_twist]
      rfl
    simpa only [abs_eq_zero] using (exact_quadratic_iff hab hbc hcd (abs_nonneg d)).mp repr
  · rintro (rfl | large)
    · exact ⟨degreeThree a b c,degreeThree_exact a b c⟩
    · have h : dominant a b c d = true := by simpa only [dominant,decide_eq_true_eq] using large
      exact ⟨dominantShape a b c d,fun x y z w => dominant_exact a b c d x y z w h⟩

#print axioms star_min
#print axioms dominant_exact
#print axioms exact_quadratic_iff
#print axioms signed_exact_quadratic_iff

end CanonicalResidual.NAE.QuadraticStar
