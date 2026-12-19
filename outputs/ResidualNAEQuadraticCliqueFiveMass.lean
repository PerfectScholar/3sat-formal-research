import ResidualNAEQuadraticCliqueFiveContraction

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary

open Iteration (evalInteger live_hit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (expand lookup)
open scoped BigOperators

set_option maxHeartbeats 5200000

abbrev Ports := Port → Nat
abbrev Pins := Port → Bool

def pairs : Finset (Port × Port) := Finset.univ.filter fun e => e.1 < e.2

def quadratic (c : Int) (w : Port × Port → Int) (s : Pins) : Int :=
  c + ∑ e ∈ pairs, intSpin (s e.1 == s e.2) (w e)

def IsConditionalMinimum (p : Ports) (s : Pins) (xs : List Coupling) (v : Int) : Prop :=
  (∃ a : Nat → Bool, (∀ i, a (p i) = s i) ∧ evalInteger xs a = v) ∧
    ∀ a : Nat → Bool, (∀ i, a (p i) = s i) → v ≤ evalInteger xs a

theorem pinned_threshold_equiv {p : Ports} {s : Pins} {xs : List Coupling} {v d c : Int}
    {w : Port × Port → Int} (positive : 0 < d) (minimum : IsConditionalMinimum p s xs v)
    (form : quadratic c w s = d*v) (threshold : Int) :
    (∃ a : Nat → Bool, (∀ i, a (p i) = s i) ∧ evalInteger xs a ≤ threshold) ↔
      quadratic c w s ≤ d*threshold := by
  rw [form]
  constructor
  · rintro ⟨a,pins,ok⟩
    exact Int.mul_le_mul_of_nonneg_left ((minimum.2 a pins).trans ok) positive.le
  · intro ok
    obtain ⟨a,pins,value⟩ := minimum.1
    exact ⟨a,pins,value.trans_le (le_of_mul_le_mul_left ok positive)⟩

private theorem sum_pair_score {n : Nat} (a b : Fin n → Bool) (w : Int) :
    (∑ i, intSpin (a i == b i) w) = unitScore a b * w := by
  rw [unitScore,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  cases a i == b i <;> simp [intSpin]

theorem quadratic_signed_mass {p : Ports} {xs : List Coupling} {f : Pins → Int}
    {d c : Int} {w : Port × Port → Int} (positive : 0 < d)
    (minima : ∀ s, IsConditionalMinimum p s xs (f s))
    (form : ∀ s, quadratic c w s = d*f s) :
    -c + (∑ e ∈ pairs, ((w e).natAbs : Int)) ≤ d*(Budget.edgeMass xs : Int) := by
  classical
  obtain ⟨col,view⟩ := contrast_realizes_signs (fun i j => decide (0 ≤ w (i,j)))
  let pinIn (j : Fin 4) (i : Port) := col i j
  let pinOut (j : Fin 2) (i : Port) := contract (col i) j
  let a (j : Fin 4) := ((minima (pinIn j)).1).choose
  have source (j : Fin 4) : (∀ i, a j (p i) = pinIn j i) ∧ evalInteger xs (a j) = f (pinIn j) :=
    ((minima (pinIn j)).1).choose_spec
  have pin (j : Fin 2) (i : Port) : recode a j (p i) = pinOut j i := by
    unfold recode pinOut
    congr 1
    funext k
    exact (source k).1 i
  have out (j : Fin 2) : quadratic c w (pinOut j) ≤ d*evalInteger xs (recode a j) := by
    rw [form]
    exact Int.mul_le_mul_of_nonneg_left ((minima (pinOut j)).2 _ (pin j)) positive.le
  have inEq (j : Fin 4) : quadratic c w (pinIn j) = d*evalInteger xs (a j) := by
    rw [form,(source j).2]
  have got := score_contraction xs a
  have sumOut := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) (fun j _ => out j)
  have sumIn : (∑ j, quadratic c w (pinIn j)) = ∑ j, d*evalInteger xs (a j) :=
    Finset.sum_congr rfl (fun j _ => inEq j)
  rw [← Finset.mul_sum] at sumOut sumIn
  have combined :
      (∑ j, quadratic c w (pinOut j)) - (∑ j, quadratic c w (pinIn j)) ≤
        d * (2*(Budget.edgeMass xs : Int)) := by
    have scaled := Int.mul_le_mul_of_nonneg_left got positive.le
    rw [mul_sub] at scaled
    omega
  have spinAbs (v : Int) : intSpin (decide (0 ≤ v)) 2 * v = 2*(v.natAbs : Int) := by
    rw [Int.natCast_natAbs]
    by_cases h : 0 ≤ v
    · simp [intSpin,h,abs_of_nonneg h]
    · simp [intSpin,h,abs_of_neg (lt_of_not_ge h)]
  have pairDelta :
      ∀ e ∈ pairs,
        (∑ j, intSpin (pinOut j e.1 == pinOut j e.2) (w e)) -
          (∑ j, intSpin (pinIn j e.1 == pinIn j e.2) (w e)) = 2*(w e).natAbs := by
    rintro ⟨i,j⟩ he
    have ord := (Finset.mem_filter.mp he).2
    change (∑ k, intSpin (contract (col i) k == contract (col j) k) (w (i,j))) -
        (∑ k, intSpin (col i k == col j k) (w (i,j))) = _
    rw [sum_pair_score,sum_pair_score,← sub_mul]
    change contrast (col i) (col j) * w (i,j) = _
    rw [view i j ord,spinAbs]
  have identity : (∑ j, quadratic c w (pinOut j)) - (∑ j, quadratic c w (pinIn j)) =
      2*(-c + (∑ e ∈ pairs, ((w e).natAbs : Int))) := by
    unfold quadratic
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have sums :
        (∑ j, ∑ e ∈ pairs, intSpin (pinOut j e.1 == pinOut j e.2) (w e)) -
          (∑ j, ∑ e ∈ pairs, intSpin (pinIn j e.1 == pinIn j e.2) (w e)) =
            ∑ e ∈ pairs, (2*(w e).natAbs : Int) := by
      rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))),← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl pairDelta
    rw [← Finset.mul_sum] at sums
    omega
  rw [identity,mul_left_comm d 2] at combined
  omega

private def flipModel {n : Nat} (i : Fin n) (a : Fin n → Bool) (j : Fin n) : Bool :=
  if j = i then !(a j) else a j

private def flipEquiv {n : Nat} (i : Fin n) : Equiv.Perm (Fin n → Bool) where
  toFun := flipModel i
  invFun := flipModel i
  left_inv := fun a => funext (by intro j; by_cases h : j = i <;> simp [flipModel,h])
  right_inv := fun a => funext (by intro j; by_cases h : j = i <;> simp [flipModel,h])

private theorem mean_spin_zero {n : Nat} {i j : Fin n} (neq : i ≠ j) (w : Int) :
    (∑ a : Fin n → Bool, intSpin (a i == a j) w) = 0 := by
  let f (a : Fin n → Bool) := intSpin (a i == a j) w
  have neg (a : Fin n → Bool) : f ((flipEquiv i) a) = -f a := by
    have fj : j ≠ i := Ne.symm neq
    change intSpin (flipModel i a i == flipModel i a j) w = -intSpin (a i == a j) w
    simp only [flipModel,ite_true,ite_eq_right fj]
    cases a i <;> cases a j <;> simp [intSpin]
  have rearrange := Equiv.sum_comp (flipEquiv i) f
  have relation : (∑ a, f a) = -(∑ a, f a) := by
    rw [← Finset.sum_neg_distrib,← rearrange]
    exact Finset.sum_congr rfl (fun a _ => neg a)
  exact (show (∑ a, f a) = 0 by omega)

private def lift (n : Nat) (a : Fin n → Bool) (v : Nat) : Bool := if h : v < n then a ⟨v,h⟩ else false

private theorem mean_graph_zero {n : Nat} (xs : List Coupling)
    (room : ∀ e ∈ xs, e.1.1 < n ∧ e.1.2 < n) (loopless : ∀ e ∈ xs, e.1.1 ≠ e.1.2) :
    (∑ a : Fin n → Bool, evalInteger xs (lift n a)) = 0 := by
  induction xs with
  | nil => simp [evalInteger]
  | cons r xs ih =>
    have xy := room r List.mem_cons_self
    have distinct := loopless r List.mem_cons_self
    have tl := ih (fun e he => room e (List.mem_cons_of_mem _ he))
      (fun e he => loopless e (List.mem_cons_of_mem _ he))
    have cons (a : Nat → Bool) : evalInteger (r::xs) a =
        intSpin (a r.1.1 == a r.1.2) r.2 + evalInteger xs a := rfl
    simp only [cons,Finset.sum_add_distrib,tl,add_zero,lift,dite_eq_left xy.1,dite_eq_left xy.2]
    exact mean_spin_zero (fun eq => distinct (congrArg Fin.val eq)) r.2

theorem loopless_offset_nonpositive {p : Ports} {xs : List Coupling} {f : Pins → Int}
    {d c : Int} {w : Port × Port → Int} (pinDistinct : Function.Injective p)
    (loopless : ∀ e ∈ xs, e.1.1 ≠ e.1.2) (positive : 0 < d)
    (minima : ∀ s, IsConditionalMinimum p s xs (f s))
    (form : ∀ s, quadratic c w s = d*f s) : c ≤ 0 := by
  classical
  let vs := (liveNames xs).toFinset ∪ (Finset.univ.image p)
  let n := vs.sup id + 1
  have enough (v : Nat) (seen : v ∈ vs) : v < n := by
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) seen)
  have room (e : Coupling) (he : e ∈ xs) : e.1.1 < n ∧ e.1.2 < n := by
    exact ⟨enough _ (Finset.mem_union_left _ (by simpa using live_hit.mpr ⟨e,he,Or.inl rfl⟩)),
      enough _ (Finset.mem_union_left _ (by simpa using live_hit.mpr ⟨e,he,Or.inr rfl⟩))⟩
  let port (i : Port) : Fin n := ⟨p i,enough _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩
  let s (a : Fin n → Bool) (i : Port) := a (port i)
  have pin (a : Fin n → Bool) (i : Port) : lift n a (p i) = s a i := by
    have good : p i < n := (port i).isLt
    rw [lift,dite_eq_left good]
  have edgeTerm :
      (∑ a : Fin n → Bool, ∑ e ∈ pairs, intSpin (s a e.1 == s a e.2) (w e)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e he
    have ne : port e.1 ≠ port e.2 := by
      intro eq
      exact (ne_of_lt (Finset.mem_filter.mp he).2) (pinDistinct (congrArg Fin.val eq))
    exact mean_spin_zero ne (w e)
  have sumQ : (∑ a : Fin n → Bool, quadratic c w (s a)) = ((Fintype.card (Fin n → Bool) : Nat) : Int) * c := by
    simp only [quadratic,Finset.sum_add_distrib,edgeTerm,add_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have compare (a : Fin n → Bool) : quadratic c w (s a) ≤ d*evalInteger xs (lift n a) := by
    rw [form]
    exact Int.mul_le_mul_of_nonneg_left ((minima (s a)).2 _ (pin a)) positive.le
  have sumBound := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n → Bool))) (fun a _ => compare a)
  rw [sumQ,← Finset.mul_sum,mean_graph_zero xs room loopless,mul_zero] at sumBound
  have card : 0 < (Fintype.card (Fin n → Bool) : Int) := by exact_mod_cast Fintype.card_pos
  by_contra! fail
  exact (not_lt_of_ge sumBound) (mul_pos card fail)

theorem loopless_mass {p : Ports} {xs : List Coupling} {f : Pins → Int} {d c : Int} {w : Port × Port → Int}
    (pinDistinct : Function.Injective p) (loopless : ∀ e ∈ xs, e.1.1 ≠ e.1.2) (positive : 0 < d)
    (minima : ∀ s, IsConditionalMinimum p s xs (f s))
    (form : ∀ s, quadratic c w s = d*f s) :
    c.natAbs + (∑ e ∈ pairs, (w e).natAbs) ≤ d.natAbs * Budget.edgeMass xs := by
  have no := loopless_offset_nonpositive pinDistinct loopless positive minima form
  have h := quadratic_signed_mass positive minima form
  apply Int.ofNat_le.mp
  simp only [Int.natCast_add,Int.natCast_mul, Nat.cast_sum,Int.natCast_natAbs,
    abs_of_nonpos no,abs_of_pos positive]
  simpa only [← Int.natCast_natAbs] using h

theorem conditional_quadratic_mass {p : Ports} {xs : List Coupling} {f : Pins → Int}
    {d c : Int} {w : Port × Port → Int} (pinDistinct : Function.Injective p) (positive : 0 < d)
    (minima : ∀ s, IsConditionalMinimum p s xs (f s))
    (form : ∀ s, quadratic c w s = d*f s) :
    c.natAbs + (∑ e ∈ pairs, (w e).natAbs) ≤ d.natAbs * Budget.edgeMass xs := by
  let r := Budget.normalize (0,xs)
  have empty (a : Nat → Bool) : expand [] a = a := by funext v; simp [expand,lookup]
  have reading (a : Nat → Bool) : evalInteger xs a = evalInteger r.2 a - r.1 := by
    simpa only [r,Budget.normalize,empty] using PairBoundary.transported_value [] xs a
  have normalized (s : Pins) : IsConditionalMinimum p s r.2 (f s + r.1) := by
    obtain ⟨⟨a,ha,eq⟩,lower⟩ := minima s
    have value := reading a
    refine ⟨⟨a,ha,by omega⟩,?_⟩
    intro b hb
    have ref := lower b hb
    have target := reading b
    omega
  have q (s : Pins) : quadratic (c+d*r.1) w s = d*(f s+r.1) := by
    have h := form s
    simp only [quadratic,mul_add] at h ⊢
    omega
  have loopless (e : Coupling) (h : e ∈ r.2) : e.1.1 ≠ e.1.2 :=
    ne_of_lt ((Fixed.normalize_canonical (0,xs)).2 e h).1
  have norm := loopless_mass pinDistinct loopless positive normalized q
  have shifted : c + d*r.1 + -(d*r.1) = c := by omega
  have shift : c.natAbs ≤ (c+d*r.1).natAbs + d.natAbs*r.1.natAbs := by
    simpa only [shifted,Int.natAbs_mul,Int.natAbs_neg] using
      (Int.natAbs_add_le (c+d*r.1) (-(d*r.1)))
  have original : Budget.mass r ≤ Budget.edgeMass xs := by
    simpa only [r,Budget.normalize,Budget.mass,Int.natAbs_zero,zero_add] using Budget.transport_mass [] (0,xs)
  have cap := Nat.mul_le_mul_left d.natAbs original
  rw [Budget.mass,Nat.mul_add] at cap
  omega

#print axioms pinned_threshold_equiv
#print axioms quadratic_signed_mass
#print axioms loopless_offset_nonpositive
#print axioms loopless_mass
#print axioms conditional_quadratic_mass

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary
