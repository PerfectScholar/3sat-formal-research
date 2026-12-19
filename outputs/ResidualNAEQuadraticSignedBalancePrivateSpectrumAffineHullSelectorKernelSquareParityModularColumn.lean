import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModular

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
set_option maxHeartbeats 3000000

theorem scalar_exact (m a b : Int) :
    (∃ x : Int,Int.ModEq m (a*x) b)↔(Int.gcd a m:Int)∣b := by
  constructor
  · rintro ⟨x,h⟩
    have one := (Int.gcd_dvd_left a m).mul_right x
    have other := (Int.gcd_dvd_right a m).trans (Int.modEq_iff_dvd.mp h)
    have both := Int.dvd_add one other
    convert both using 1; ring
  · rintro ⟨t,h⟩
    refine ⟨Int.gcdA a m*t,Int.modEq_iff_dvd.mpr ⟨Int.gcdB a m*t,?_⟩⟩
    rw [h,Int.gcd_eq_gcd_ab]
    ring

def factor (m a : Int) : Int := m/(Int.gcd a m:Int)

theorem factor_mul (m a : Int) : factor m a*(Int.gcd a m:Int)=m :=
  Int.ediv_mul_cancel (Int.gcd_dvd_right a m)

def projectedRaw (n : Nat) (m : Int) (i : Nat) (p : Row) : Row :=
  let f := factor m (coeff p i)
  ((List.range n).map (fun j=>if j=i then 0 else f*coeff p j),f*p.2)

def projectedRow (n : Nat) (m : Int) (i : Nat) (p : Row) : Row := norm n m (projectedRaw n m i p)

theorem projected_coeff (n : Nat) (m : Int) (i j : Nat) (p : Row) (hj : j<n) :
    coeff (projectedRaw n m i p) j=(if j=i then 0 else factor m (coeff p i)*coeff p j) :=
  List.getD_map_range _ 0 hj

theorem projected_value (n : Nat) (m : Int) (i : Nat) (p : Row) (z : Nat→Int) :
    value n (projectedRaw n m i p) z=factor m (coeff p i)*value n p (Function.update z i 0) := by
  unfold value
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j jm
  rw [projected_coeff n m i j p (Finset.mem_range.mp jm)]
  by_cases eq : j=i
  · subst j; simp
  · simp [eq,mul_assoc]

theorem projected_exact (n : Nat) (m : Int) (i : Nat) (p : Row) (z : Nat→Int) (hi : i<n) (pos : 0<m) :
    Holds n m (projectedRow n m i p) z↔∃ t : Int,Holds n m p (Function.update z i t) := by
  let a := coeff p i
  let b := value n p (Function.update z i 0)
  let g : Int := Int.gcd a m
  let f := factor m a
  have fm : f*g=m := factor_mul m a
  have fne : f≠0 := by intro h; rw [h,zero_mul] at fm; omega
  have changeValue (t : Int) : value n p (Function.update z i t)=b+a*t := by
    rw [Dyadic.update_value n p z i hi t]
    unfold b
    rw [Dyadic.update_value n p z i hi 0]
    unfold a
    ring
  rw [projectedRow,norm_exact]
  change Int.ModEq m (value n (projectedRaw n m i p) z) (f*p.2)↔∃ t,_ 
  rw [projected_value]
  change Int.ModEq m (f*b) (f*p.2)↔_
  have cancels : Int.ModEq m (f*b) (f*p.2)↔Int.ModEq g b p.2 := by
    rw [←fm]
    exact Int.ModEq.mul_left_cancel_iff' fne
  rw [cancels,Int.modEq_iff_dvd,←scalar_exact m a (p.2-b)]
  constructor
  · rintro ⟨t,eq⟩
    refine ⟨t,?_⟩
    change Int.ModEq m (value n p (Function.update z i t)) p.2
    rw [changeValue]
    have h := eq.add_left b
    simpa only [add_sub_cancel] using h
  · rintro ⟨t,h⟩
    change Int.ModEq m (value n p (Function.update z i t)) p.2 at h
    rw [changeValue] at h
    have h' := h.sub_right b
    rw [show b+a*t-b=a*t by ring] at h'
    exact ⟨t,h'⟩

theorem projected_zero (n : Nat) (m : Int) (i : Nat) (p : Row) (hi : i<n) :
    coeff (projectedRow n m i p) i=0 := by
  rw [projectedRow,norm_coeff _ _ _ _ hi,projected_coeff n m i i p hi]
  simp

theorem projected_preserves_zero (n : Nat) (m : Int) (i j : Nat) (p : Row) (hj : j<n)
    (zero : coeff p j=0) : coeff (projectedRow n m i p) j=0 := by
  rw [projectedRow,norm_coeff _ _ _ _ hj,projected_coeff n m i j p hj,zero]
  by_cases h : j=i <;> simp [h]

def zeroRow (n : Nat) : Row := (List.replicate n 0,0)

theorem zero_coeff (n i : Nat) (hi : i<n) : coeff (zeroRow n) i=0 := by
  have ht : i<(List.replicate n (0:Int)).length := by simpa using hi
  change (List.replicate n (0:Int)).getD i 0=0
  rw [List.getD_eq_getElem _ _ ht]
  simp

theorem zero_row_holds (n : Nat) (m : Int) (z : Nat→Int) : Holds n m (zeroRow n) z := by
  have eq : value n (zeroRow n) z=0 := by
    unfold value
    apply Finset.sum_eq_zero
    intro i im
    rw [zero_coeff n i (Finset.mem_range.mp im),zero_mul]
  unfold Holds
  rw [eq]
  rfl

theorem zero_row_bounded (n : Nat) (m : Int) (pos : 0<m) : Bounded n m (zeroRow n) := by simp [Bounded,zeroRow,pos]

def workPair (n : Nat) (m : Int) (i : Nat) (p : Pair) : Pair :=
  let q := max 1 m
  pairSolve n q i (norm n q p.1,norm n q p.2)

def safePair (n : Nat) (m : Int) (i : Nat) (p : Pair) : Pair :=
  if 0<m then workPair n m i p else p

theorem safe_pair_exact (n : Nat) (m : Int) (i : Nat) (p : Pair) (z : Nat→Int) :
    PairHolds n m (safePair n m i p) z↔PairHolds n m p z := by
  by_cases pos : 0<m
  · rw [safePair,ite_eq_left pos,workPair,max_eq_right (by omega : 1≤m),pairSolve,pair_iterate_exact]
    exact (norm_exact n m p.1 z).and (norm_exact n m p.2 z)
  · simp [safePair,pos]

theorem safe_pair_bound (n : Nat) (m : Int) (i : Nat) (p : Pair) (pos : 0<m) :
    PairBound n m (safePair n m i p) := by
  rw [safePair,ite_eq_left pos,workPair,max_eq_right (by omega : 1≤m),pairSolve]
  exact pair_iterate_bounded _ _ _ _ pos ⟨norm_bounded n m pos _,norm_bounded n m pos _⟩ _

theorem safe_pair_clear (n : Nat) (m : Int) (i : Nat) (p : Pair) (hi : i<n) (pos : 0<m) :
    coeff (safePair n m i p).2 i=0 := by
  rw [safePair,ite_eq_left pos,workPair,max_eq_right (by omega : 1≤m)]
  exact pair_solve_clears _ _ _ _ hi pos ⟨norm_bounded n m pos _,norm_bounded n m pos _⟩

theorem safe_pair_zero (n : Nat) (m : Int) (i j : Nat) (p : Pair) (hj : j<n)
    (h1 : coeff p.1 j=0) (h2 : coeff p.2 j=0) :
    coeff (safePair n m i p).1 j=0 ∧ coeff (safePair n m i p).2 j=0 := by
  by_cases pos : 0<m
  · rw [safePair,ite_eq_left pos,workPair,max_eq_right (by omega : 1≤m),pairSolve]
    apply pair_iterate_zero _ _ _ _ _ _ hj
    · rw [norm_coeff n m p.1 j hj,h1,Int.zero_emod]
    · rw [norm_coeff n m p.2 j hj,h2,Int.zero_emod]
  · simp [safePair,pos,h1,h2]

abbrev Packed := Row×Rows

def accumulate (n : Nat) (m : Int) (i : Nat) (s : Packed) (r : Row) : Packed :=
  let p := safePair n m i (s.1,r)
  (p.1,p.2::s.2)

def prepare (n : Nat) (m : Int) (i : Nat) (rs : Rows) : Packed :=
  rs.foldl (accumulate n m i) (zeroRow n,[])

def Models (n : Nat) (m : Int) (rs : Rows) (z : Nat→Int) : Prop := ∀ r∈rs,Holds n m r z

def PackedHolds (n : Nat) (m : Int) (s : Packed) (z : Nat→Int) : Prop :=
  Holds n m s.1 z∧Models n m s.2 z

theorem accumulate_exact (n : Nat) (m : Int) (i : Nat) (s : Packed) (r : Row) (z : Nat→Int) :
    PackedHolds n m (accumulate n m i s r) z↔PackedHolds n m s z∧Holds n m r z := by
  have eq := safe_pair_exact n m i (s.1,r) z
  unfold PackedHolds at *
  unfold PairHolds at eq
  simp only [accumulate,Models,List.forall_mem_cons]
  tauto

theorem fold_exact (n : Nat) (m : Int) (i : Nat) (s : Packed) (rs : Rows) (z : Nat→Int) :
    PackedHolds n m (rs.foldl (accumulate n m i) s) z↔PackedHolds n m s z∧Models n m rs z := by
  induction rs generalizing s with
  | nil => simp [Models]
  | cons r rs ih =>
    rw [List.foldl_cons,ih,accumulate_exact]
    simp only [Models,List.forall_mem_cons]
    tauto

theorem prepare_exact (n : Nat) (m : Int) (i : Nat) (rs : Rows) (z : Nat→Int) :
    PackedHolds n m (prepare n m i rs) z↔Models n m rs z := by
  have zero : PackedHolds n m (zeroRow n,[]) z := ⟨zero_row_holds n m z,by simp [Models]⟩
  rw [prepare,fold_exact]
  exact ⟨And.right,fun h=>⟨zero,h⟩⟩

def RowsBound (n : Nat) (m : Int) (rs : Rows) : Prop := ∀ r∈rs,Bounded n m r

def PackedBound (n : Nat) (m : Int) (i : Nat) (s : Packed) : Prop :=
  Bounded n m s.1∧RowsBound n m s.2∧∀ r∈s.2,coeff r i=0

theorem accumulate_bound (n : Nat) (m : Int) (i : Nat) (s : Packed) (r : Row)
    (hi : i<n) (pos : 0<m) (ok : PackedBound n m i s) (_hr : Bounded n m r) :
    PackedBound n m i (accumulate n m i s r) := by
  have paired := safe_pair_bound n m i (s.1,r) pos
  have z := safe_pair_clear n m i (s.1,r) hi pos
  refine ⟨paired.1,?_,?_⟩
  · intro v vm
    rcases List.mem_cons.mp vm with rfl|tail
    · exact paired.2
    · exact ok.2.1 v tail
  · intro v vm
    rcases List.mem_cons.mp vm with rfl|tail
    · exact z
    · exact ok.2.2 v tail

theorem fold_bound (n : Nat) (m : Int) (i : Nat) (s : Packed) (rs : Rows)
    (hi : i<n) (pos : 0<m) (ok : PackedBound n m i s) (fit : RowsBound n m rs) :
    PackedBound n m i (rs.foldl (accumulate n m i) s) := by
  induction rs generalizing s with
  | nil => exact ok
  | cons r rs ih =>
    exact ih _ (accumulate_bound n m i s r hi pos ok (fit r List.mem_cons_self))
      (fun v vm=>fit v (List.mem_cons_of_mem _ vm))

theorem prepare_bound (n : Nat) (m : Int) (i : Nat) (rs : Rows) (hi : i<n) (pos : 0<m)
    (ok : RowsBound n m rs) : PackedBound n m i (prepare n m i rs) :=
  fold_bound n m i _ rs hi pos ⟨zero_row_bounded n m pos,by simp [RowsBound],by simp⟩ ok

def RowsZero (rs : Rows) (j : Nat) : Prop := ∀ r∈rs,coeff r j=0

def PackedZero (s : Packed) (j : Nat) : Prop := coeff s.1 j=0∧RowsZero s.2 j

theorem accumulate_zero (n : Nat) (m : Int) (i j : Nat) (s : Packed) (r : Row) (hj : j<n)
    (ok : PackedZero s j) (hr : coeff r j=0) : PackedZero (accumulate n m i s r) j := by
  have p := safe_pair_zero n m i j (s.1,r) hj ok.1 hr
  refine ⟨p.1,?_⟩
  intro v vm
  rcases List.mem_cons.mp vm with rfl|tail
  · exact p.2
  · exact ok.2 v tail

theorem fold_zero (n : Nat) (m : Int) (i j : Nat) (s : Packed) (rs : Rows) (hj : j<n)
    (ok : PackedZero s j) (fit : RowsZero rs j) : PackedZero (rs.foldl (accumulate n m i) s) j := by
  induction rs generalizing s with
  | nil => exact ok
  | cons r rs ih =>
    exact ih _ (accumulate_zero n m i j s r hj ok (fit r List.mem_cons_self))
      (fun v vm=>fit v (List.mem_cons_of_mem _ vm))

theorem prepare_zero (n : Nat) (m : Int) (i j : Nat) (rs : Rows) (hj : j<n) (fit : RowsZero rs j) :
    PackedZero (prepare n m i rs) j :=
  fold_zero n m i j _ rs hj ⟨zero_coeff n j hj,by simp [RowsZero]⟩ fit

def eliminate (n : Nat) (m : Int) (i : Nat) (rs : Rows) : Rows :=
  let s := prepare n m i rs
  projectedRow n m i s.1::s.2

def Feasible (n : Nat) (m : Int) (rs : Rows) : Prop := ∃ z,Models n m rs z

theorem eliminate_exact (n : Nat) (m : Int) (i : Nat) (rs : Rows) (hi : i<n) (pos : 0<m)
    (ok : RowsBound n m rs) : Feasible n m (eliminate n m i rs)↔Feasible n m rs := by
  let s := prepare n m i rs
  have bounds := prepare_bound n m i rs hi pos ok
  constructor
  · rintro ⟨z,fit⟩
    have hp : Holds n m (projectedRow n m i s.1) z := fit _ List.mem_cons_self
    obtain ⟨t,solved⟩ := (projected_exact n m i s.1 z hi pos).mp hp
    refine ⟨Function.update z i t,(prepare_exact n m i rs _).mp ⟨solved,?_⟩⟩
    intro r rm
    have rowFit := fit r (List.mem_cons_of_mem _ rm)
    have same := Dyadic.update_value n r z i hi t
    rw [bounds.2.2 r rm,zero_mul,add_zero] at same
    unfold Holds
    rw [same]
    exact rowFit
  · rintro ⟨z,fit⟩
    have base := (prepare_exact n m i rs z).mpr fit
    refine ⟨z,?_⟩
    intro r rm
    rcases List.mem_cons.mp rm with rfl|tail
    · apply (projected_exact n m i s.1 z hi pos).mpr
      refine ⟨z i,?_⟩
      unfold Holds
      rw [Dyadic.update_value n s.1 z i hi (z i),sub_self,mul_zero,add_zero]
      exact base.1
    · exact base.2 _ tail

theorem eliminate_bound (n : Nat) (m : Int) (i : Nat) (rs : Rows) (hi : i<n) (pos : 0<m)
    (ok : RowsBound n m rs) : RowsBound n m (eliminate n m i rs) := by
  have bound := prepare_bound n m i rs hi pos ok
  intro r rm
  rcases List.mem_cons.mp rm with rfl|tail
  · exact norm_bounded _ _ pos _
  · exact bound.2.1 _ tail

theorem eliminate_zero (n : Nat) (m : Int) (i : Nat) (rs : Rows) (hi : i<n) (pos : 0<m)
    (ok : RowsBound n m rs) : RowsZero (eliminate n m i rs) i := by
  have bound := prepare_bound n m i rs hi pos ok
  intro r rm
  rcases List.mem_cons.mp rm with rfl|tail
  · exact projected_zero _ _ _ _ hi
  · exact bound.2.2 _ tail

theorem eliminate_preserves_zero (n : Nat) (m : Int) (i j : Nat) (rs : Rows) (hj : j<n)
    (fit : RowsZero rs j) : RowsZero (eliminate n m i rs) j := by
  have base := prepare_zero n m i j rs hj fit
  intro r rm
  rcases List.mem_cons.mp rm with rfl|tail
  · exact projected_preserves_zero _ _ _ _ _ hj base.1
  · exact base.2 _ tail

#print axioms scalar_exact
#print axioms projected_exact
#print axioms prepare_exact
#print axioms prepare_bound
#print axioms eliminate_exact
#print axioms eliminate_bound
#print axioms eliminate_zero
#print axioms eliminate_preserves_zero

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular


