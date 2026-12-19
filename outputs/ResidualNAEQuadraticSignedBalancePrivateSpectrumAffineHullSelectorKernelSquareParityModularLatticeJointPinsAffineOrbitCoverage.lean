import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPinsAffineOrbitMembership

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
set_option maxHeartbeats 3000000

def readPoint (p : Point) (i : Nat) : Int := PrimitiveModFour.truth (p.getD i false)

theorem aug_read (R : Type*) [Ring R] (n : Nat) (p : Point) (i : Nat) (hi : i<n) :
    augVec R n p ⟨i,by omega⟩=(readPoint p i:R) := by simp [augVec,augCell,readPoint,hi]

theorem aug_last (R : Type*) [Ring R] (n : Nat) (p : Point) :
    augVec R n p (Fin.last n)=1 := by simp [augVec,augCell]

theorem rational_coordinate_value (n i : Nat) (b : Int) (z : Nat→ℚ) (hi : i<n) :
    rationalValue n (coordinateRow n i b) z=z i := by
  unfold rationalValue
  calc
    _ = ∑ j∈Finset.range n,(if j=i then (1:ℚ) else 0)*z j := by
      apply Finset.sum_congr rfl
      intro j jm
      have h : coeff (coordinateRow n i b) j=(if j=i then 1 else 0) :=
        List.getD_map_range _ 0 (Finset.mem_range.mp jm)
      rw [h]
      split <;> simp
    _ = _ := by simp [ite_mul,Finset.sum_ite_eq',hi]

theorem rational_combo (n : Nat) (r : Row) {h : Nat} (c : Fin h→ℚ) (z : Fin h→Nat→Int) :
    rationalValue n r (fun j=>∑ i,c i*(z i j:ℚ))=∑ i,c i*(value n r (z i):ℚ) := by
  unfold rationalValue value
  simp only [Finset.mul_sum,Int.cast_sum,Int.cast_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem integer_combo (n : Nat) (r : Row) {h : Nat} (c : Fin h→Int) (z : Fin h→Nat→Int) :
    value n r (fun j=>∑ i,c i*z i j)=∑ i,c i*value n r (z i) := by
  unfold value
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem rational_cover_span (n : Nat) (rs : Rows) (is : List Nat) (ps : Points) (p : Point)
    (scope : Scoped n is) (cover : ∀ q∈ps,Covered n rs is (readPoint q))
    (mem : augVec ℚ n p∈qSpan n ps) :
    RationalFeasible n (pinSystem n rs is (readPoint p)) := by
  classical
  have each (i : Fin ps.length) := cover ps[i.val] (List.getElem_mem i.isLt)
  choose z zfit zpins using each
  obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mem
  have total : (∑ i,c i)=1 := by
    have h := congrFun eq (Fin.last n)
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,aug_last] using h
  have coord (j : Nat) (jm : j∈is) :
      (∑ i,c i*(z i j:ℚ))=(readPoint p j:ℚ) := by
    have h := congrFun eq (⟨j,by have := scope j jm; omega⟩ : Fin (n+1))
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,aug_read ℚ n _ j (scope j jm)] at h
    simpa only [zpins _ j jm] using h
  let w := fun j=>∑ i,c i*(z i j:ℚ)
  refine ⟨w,fun r rm=>?_⟩
  rcases List.mem_append.mp rm with pre|old
  · obtain ⟨j,jm,rfl⟩ := List.mem_map.mp pre
    rw [rational_coordinate_value n j _ w (scope j jm)]
    exact coord j jm
  · rw [rational_combo]
    have h : ∀ i,value n r (z i)=r.2 := fun i=>zfit i r old
    simp only [h,←Finset.sum_mul,total,one_mul]

theorem modular_cover_span (n m : Nat) (rs : Rows) (is : List Nat) (ps : Points) (p : Point)
    (scope : Scoped n is) (cover : ∀ q∈ps,Covered n rs is (readPoint q))
    (mem : augVec (ZMod m) n p∈mSpan n m ps) :
    Feasible n (m:Int) (pinSystem n rs is (readPoint p)) := by
  classical
  have each (i : Fin ps.length) := cover ps[i.val] (List.getElem_mem i.isLt)
  choose z zfit zpins using each
  obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp mem
  have total : ((∑ i,c i:Int):ZMod m)=1 := by
    have h := congrFun eq (Fin.last n)
    simpa [Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul,aug_last,Int.cast_sum] using h
  have coord (j : Nat) (jm : j∈is) :
      ((∑ i,c i*z i j:Int):ZMod m)=(readPoint p j:ZMod m) := by
    let k : Fin (n+1) := ⟨j,by have := scope j jm; omega⟩
    have h := congrFun eq k
    have e : (∑ i,(c i:ZMod m)*(readPoint ps[i.val] j:ZMod m))=(readPoint p j:ZMod m) := by
      calc
        _ = ∑ i,(c i • augVec (ZMod m) n ps[i.val]) k := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Pi.smul_apply,zsmul_eq_mul]
          change (c i:ZMod m)*(readPoint ps[i.val] j:ZMod m)=(c i:ZMod m)*augVec (ZMod m) n ps[i.val] k
          rw [aug_read (ZMod m) n _ j (scope j jm)]
        _ = _ := by simpa only [Finset.sum_apply,aug_read (ZMod m) n _ j (scope j jm),k] using h
    simpa only [zpins _ j jm,Int.cast_sum,Int.cast_mul] using e
  let w := fun j=>∑ i,c i*z i j
  refine ⟨w,fun r rm=>?_⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  rcases List.mem_append.mp rm with pre|old
  · obtain ⟨j,jm,rfl⟩ := List.mem_map.mp pre
    rw [coordinate_value n j _ w (scope j jm)]
    exact coord j jm
  · rw [integer_combo]
    simp only [show ∀ i,value n r (z i)=r.2 from fun i=>zfit i r old,←Finset.sum_mul,Int.cast_mul,total,one_mul]

def pinModulus (n : Nat) (rs : Rows) (is : List Nat) : Nat :=
  (divisor n (pinSystem n rs is (fun _=>0))).natAbs

theorem pin_modulus_positive (n : Nat) (rs : Rows) (is : List Nat) : 0<pinModulus n rs is :=
  Int.natAbs_pos.mpr (divisor_positive _ _).ne'

theorem pin_modulus_cast (n : Nat) (rs : Rows) (is : List Nat) (p : Point) :
    (pinModulus n rs is:Int)=divisor n (pinSystem n rs is (readPoint p)) := by
  unfold pinModulus
  rw [Int.natAbs_of_nonneg (divisor_positive _ _).le,pin_divisor_independent n rs is (fun _=>0) (readPoint p)]

theorem cover_of_known (n : Nat) (rs : Rows) (is : List Nat) (ps : Points) (p : Point)
    (scope : Scoped n is) (cover : ∀ q∈ps,Covered n rs is (readPoint q))
    (mem : Known n (pinModulus n rs is) ps p) : Covered n rs is (readPoint p) := by
  apply (pinned_solve_exact n rs is _ scope).mp
  apply (integer_solve_exact n _).mpr
  apply (integer_exact n _).mpr
  have rational := rational_cover_span n rs is ps p scope cover mem.1
  have modular := modular_cover_span n (pinModulus n rs is) rs is ps p scope cover mem.2
  rw [pin_modulus_cast n rs is p] at modular
  exact ⟨rational,modular⟩

def pointQuery (n : Nat) (rs : Rows) (is : List Nat) (m : Nat) (p : Point) : Bool :=
  withDivisor n (m:Int) (pinSystem n rs is (readPoint p))

theorem point_query_exact (n : Nat) (rs : Rows) (is : List Nat) (p : Point) (scope : Scoped n is) :
    pointQuery n rs is (pinModulus n rs is) p=true↔Covered n rs is (readPoint p) := by
  rw [←pinned_solve_exact _ _ _ _ scope,pointQuery,pin_modulus_cast,withDivisor,integer_solve_body]

def missingPoint (n : Nat) (rs : Rows) (is : List Nat) (base : Point) (moves : Points) : Option Point :=
  let m := pinModulus n rs is
  (build n m base moves).find? (fun p=> !(pointQuery n rs is m p))

theorem missing_point_sound (n : Nat) (rs : Rows) (is : List Nat) (base : Point) (moves : Points)
    (p : Point) (scope : Scoped n is) (found : missingPoint n rs is base moves=some p) :
    p∈orbit n base moves∧¬Covered n rs is (readPoint p) := by
  unfold missingPoint at found
  have mem := List.mem_of_find?_eq_some found
  have bad := List.find?_some found
  refine ⟨(build_rep n _ base moves (pin_modulus_positive n rs is)).1 mem,fun h=>?_⟩
  rw [(point_query_exact n rs is p scope).mpr h] at bad
  contradiction

theorem missing_point_complete (n : Nat) (rs : Rows) (is : List Nat) (base : Point) (moves : Points)
    (scope : Scoped n is) :
    missingPoint n rs is base moves=none↔∀ p∈orbit n base moves,Covered n rs is (readPoint p) := by
  let m := pinModulus n rs is
  have rep := build_rep n m base moves (pin_modulus_positive n rs is)
  constructor
  · intro h
    have all : ∀ p∈build n m base moves,Covered n rs is (readPoint p) := by
      intro p pm
      have good := List.find?_eq_none.mp h p pm
      apply (point_query_exact _ _ _ _ scope).mp
      simpa using good
    intro p pm
    exact cover_of_known n rs is _ p scope all (rep.2 p pm)
  · intro h
    unfold missingPoint
    apply List.find?_eq_none.mpr
    intro p pm
    have good := (point_query_exact _ _ _ _ scope).mpr (h p (rep.1 pm))
    simp [good]

#print axioms rational_cover_span
#print axioms modular_cover_span
#print axioms cover_of_known
#print axioms point_query_exact
#print axioms missing_point_sound
#print axioms missing_point_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit

