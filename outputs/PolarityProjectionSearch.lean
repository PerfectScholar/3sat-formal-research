import PolarityProjection

/-! Exact branching on fresh polarity clashes and the size of a complete memo table. -/

namespace PolarityProjection

open Finset

variable {I : Type} [DecidableEq I]

def relevant (f : NNF I) (requested : Finset I) : Finset I :=
  requested ∩ f.scope

def anySubset (s : Finset I) (test : Finset I → Bool) : Bool :=
  decide ((s.powerset.filter fun ones => test ones = true).Nonempty)

omit [DecidableEq I] in
@[simp] theorem anySubset_true (s : Finset I) (test : Finset I → Bool) :
    anySubset s test = true ↔ ∃ ones ∈ s.powerset, test ones = true := by
  simp [anySubset, Finset.Nonempty]

omit [DecidableEq I] in
private theorem extends_const (b : Bool) (fixed : Finset I) (env : I → Bool) :
    Extends (.const b) fixed env ↔ b = true := by
  exact ⟨fun ⟨_, _, holds⟩ => holds, fun holds => ⟨env, fun _ _ => rfl, holds⟩⟩

private theorem extends_literal (v : I) (p : Bool) (fixed : Finset I) (env : I → Bool) :
    Extends (.lit v p) fixed env ↔ (v ∈ fixed → env v = p) := by
  constructor
  · rintro ⟨x, agrees, holds⟩ hv
    exact (agrees v hv).symm.trans (beq_iff_eq.mp holds)
  · intro required
    let x := fun j => if j = v then p else env j
    refine ⟨x, ?_, ?_⟩
    · intro j hj
      by_cases same : j = v
      · subst j
        simpa [x] using (required hj).symm
      · simp [x, same]
    · simp [NNF.eval, x]

def solve : NNF I → Finset I → (I → Bool) → Bool
  | .const b, _, _ => b
  | .lit v p, fixed, env => if v ∈ fixed then env v == p else true
  | .or l r, fixed, env =>
    solve l (relevant l fixed) env || solve r (relevant r fixed) env
  | .and l r, fixed, env =>
    let fresh := freshClashes l r fixed
    let boundary := fixed ∪ clashes l r
    anySubset fresh fun ones =>
      let state := writeBits env fresh ones
      solve l (relevant l boundary) state && solve r (relevant r boundary) state

theorem solve_exact (f : NNF I) (fixed : Finset I) (env : I → Bool) :
    solve f fixed env = true ↔ Extends f fixed env := by
  induction f generalizing fixed env with
  | const b => exact (extends_const b fixed env).symm
  | lit v p =>
    rw [extends_literal]
    by_cases retained : v ∈ fixed <;> simp [solve, retained]
  | or l r left right =>
    rw [solve, Bool.or_eq_true_iff, left, right, extends_or]
    exact or_congr (extends_restrict l fixed env).symm (extends_restrict r fixed env).symm
  | and l r left right =>
    rw [solve, anySubset_true, extends_and_finset]
    apply exists_congr
    intro ones
    rw [Bool.and_eq_true_iff, left, right]
    exact and_congr_right fun _ => and_congr
      (extends_restrict l _ _).symm (extends_restrict r _ _).symm

theorem solve_same_boundary (f : NNF I) (fixed : Finset I) (a b : I → Bool)
    (same : Agree fixed a b) : solve f fixed a = solve f fixed b := by
  apply Bool.eq_iff_iff.mpr
  rw [solve_exact, solve_exact]
  exact extends_congr f fixed same

theorem empty_clashes_factor (l r : NNF I) (fixed : Finset I) (env : I → Bool)
    (empty : clashes l r = ∅) :
    Extends (.and l r) fixed env ↔ Extends l fixed env ∧ Extends r fixed env := by
  rw [extends_and, empty, union_empty]
  constructor
  · rintro ⟨a, same, left, right⟩
    exact ⟨(extends_congr l fixed same).mp left, (extends_congr r fixed same).mp right⟩
  · rintro ⟨left, right⟩
    exact ⟨env, fun _ _ => rfl, left, right⟩

def NNF.nodeCount : NNF I → Nat
  | .const _ | .lit _ _ => 1
  | .and l r | .or l r => l.nodeCount + r.nodeCount + 1

/-- Count all boundary assignments and all compatible local branch assignments per node. -/
def tableWork : NNF I → Finset I → Nat
  | .const _, fixed | .lit _ _, fixed => 2 ^ fixed.card
  | .or l r, fixed =>
    2 ^ fixed.card + tableWork l (relevant l fixed) + tableWork r (relevant r fixed)
  | .and l r, fixed =>
    let boundary := fixed ∪ clashes l r
    2 ^ boundary.card + tableWork l (relevant l boundary) + tableWork r (relevant r boundary)

def liveWidth : NNF I → Finset I → Nat
  | .const _, fixed | .lit _ _, fixed => fixed.card
  | .or l r, fixed =>
    max fixed.card (max (liveWidth l (relevant l fixed)) (liveWidth r (relevant r fixed)))
  | .and l r, fixed =>
    let boundary := fixed ∪ clashes l r
    max boundary.card (max (liveWidth l (relevant l boundary)) (liveWidth r (relevant r boundary)))

theorem local_checks (l r : NNF I) (fixed : Finset I) :
    2 ^ fixed.card * ((freshClashes l r fixed).powerset).card =
      2 ^ (fixed ∪ clashes l r).card := by
  rw [number_of_branches, ← pow_add]
  congr 1
  unfold freshClashes
  have h := Finset.card_sdiff_add_card_inter (s := clashes l r) (t := fixed)
  have h' := Finset.card_union_add_card_inter (s := clashes l r) (t := fixed)
  rw [union_comm fixed]
  omega

theorem tableWork_bound (f : NNF I) (fixed : Finset I) (w : Nat)
    (width : liveWidth f fixed ≤ w) : tableWork f fixed ≤ f.nodeCount * 2 ^ w := by
  induction f generalizing fixed with
  | const b =>
    simpa only [tableWork, NNF.nodeCount, one_mul, liveWidth] using
      Nat.pow_le_pow_right (by decide : 0 < 2) width
  | lit v p =>
    simpa only [tableWork, NNF.nodeCount, one_mul, liveWidth] using
      Nat.pow_le_pow_right (by decide : 0 < 2) width
  | or l r ihl ihr =>
    simp only [liveWidth, max_le_iff] at width
    have localBound := Nat.pow_le_pow_right (by decide : 0 < 2) width.1
    have left := ihl (relevant l fixed) width.2.1
    have right := ihr (relevant r fixed) width.2.2
    simp only [tableWork, NNF.nodeCount, Nat.add_mul, one_mul]
    omega
  | and l r ihl ihr =>
    simp only [liveWidth, max_le_iff] at width
    have localBound := Nat.pow_le_pow_right (by decide : 0 < 2) width.1
    have left := ihl (relevant l (fixed ∪ clashes l r)) width.2.1
    have right := ihr (relevant r (fixed ∪ clashes l r)) width.2.2
    simp only [tableWork, NNF.nodeCount, Nat.add_mul, one_mul]
    omega

private theorem pow_max_le (a b cost : Nat) (left : 2 ^ a ≤ cost) (right : 2 ^ b ≤ cost) :
    2 ^ max a b ≤ cost := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem tableWork_lower (f : NNF I) (fixed : Finset I) :
    2 ^ liveWidth f fixed ≤ tableWork f fixed := by
  induction f generalizing fixed with
  | const b => exact le_rfl
  | lit v p => exact le_rfl
  | or l r ihl ihr =>
    simp only [liveWidth, tableWork]
    refine pow_max_le _ _ _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      (pow_max_le _ _ _ ?_ ?_)
    · exact (ihl (relevant l fixed)).trans
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    · exact (ihr (relevant r fixed)).trans (Nat.le_add_left _ _)
  | and l r ihl ihr =>
    simp only [liveWidth, tableWork]
    refine pow_max_le _ _ _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      (pow_max_le _ _ _ ?_ ?_)
    · exact (ihl (relevant l (fixed ∪ clashes l r))).trans
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    · exact (ihr (relevant r (fixed ∪ clashes l r))).trans (Nat.le_add_left _ _)

end PolarityProjection

#print axioms PolarityProjection.solve_exact
#print axioms PolarityProjection.solve_same_boundary
#print axioms PolarityProjection.local_checks
#print axioms PolarityProjection.tableWork_bound
#print axioms PolarityProjection.tableWork_lower
