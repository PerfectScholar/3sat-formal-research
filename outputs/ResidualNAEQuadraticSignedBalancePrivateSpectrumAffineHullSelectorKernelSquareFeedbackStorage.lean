import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareFeedbackNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Feedback

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector Weight)
open Direction (encVector)
set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev W := encPair N I
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev R := encOption Vs

def rowCap (n : Nat) : Nat := n*(2*(4*n+3)+1)

def storageCap (n : Nat) : Nat := n*(2*rowCap n+1)+1

private theorem input_weight_size (vs : System) (v : Vector) (vm : v∈vs) (w : Weight) (wm : w∈v) :
    (W w).length≤(Vs vs).length :=
  (length_le_encList_of_mem W wm).trans (length_le_encList_of_mem V vm)

private theorem input_name_size (vs : System) (x : Nat) (xm : x∈names vs) :
    (N x).length≤(Vs vs).length := by
  obtain ⟨v,vm,mem⟩ := List.mem_flatMap.mp (List.mem_dedup.mp xm)
  obtain ⟨w,wm,eq⟩ := List.mem_map.mp mem
  rw [←eq]
  exact (length_le_encPair_left N I w).trans (input_weight_size vs v vm w wm)

private theorem input_row_count (vs : System) (v : Vector) (vm : v∈vs) :
    v.length≤(Vs vs).length :=
  (length_le_length_encList W v).trans (length_le_encList_of_mem V vm)

private theorem magnitude (z : Int) (n : Nat) (h : (I z).length≤n) : z.natAbs≤2^n := by
  rw [length_encIntBin] at h
  exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem input_mass (vs : System) (v : Vector) (vm : v∈vs) :
    TallyProject.mass v≤2^(2*(Vs vs).length) := by
  let n := (Vs vs).length
  have each (w : Weight) (wm : w∈v) : w.2.natAbs≤2^n :=
    magnitude w.2 n ((length_le_encPair_right N I w).trans (input_weight_size vs v vm w wm))
  have le : (v.map fun w=>w.2.natAbs).sum≤(v.map fun _=>2^n).sum := List.sum_le_sum each
  simp only [List.map_const',List.sum_replicate] at le
  change (v.map fun w=>w.2.natAbs).sum≤_
  calc
    _ ≤ v.length*2^n := by simpa [Nat.mul_comm] using le
    _ ≤ n*2^n := Nat.mul_le_mul_right _ (input_row_count vs v vm)
    _ ≤ 2^n*2^n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2^(2*n) := by rw [←pow_add,two_mul]

private theorem weight_bits (z : Int) (n : Nat) (h : z.natAbs≤2^(2*n)) : (I z).length≤2*n+2 := by
  rw [length_encIntBin]
  have strict : z.natAbs<2^(2*n+1) :=
    h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have size := Nat.size_le.mpr strict
  omega

theorem bounded_size (initial current : System) (bound : Bounded initial current) :
    (Vs current).length+1 ≤ storageCap (Vs initial).length := by
  let n := (Vs initial).length
  have rowBound (v : Vector) (vm : v∈current) : (V v).length ≤ rowCap n := by
    obtain ⟨old,om,len,mass⟩ := bound.rows v vm
    have limit : TallyProject.mass v≤2^(2*n) := mass.trans (input_mass initial old om)
    have each (w : Weight) (wm : w∈v) : (W w).length≤4*n+3 := by
      have name := input_name_size initial (w.1) (bound.labels (names_cover current v vm (List.mem_map_of_mem wm)))
      have part : w.2.natAbs≤TallyProject.mass v := List.le_sum_of_mem (List.mem_map_of_mem wm)
      have bits := weight_bits w.2 n (part.trans limit)
      rw [length_encPair]
      omega
    exact (length_encList_le W v each).trans
      (Nat.mul_le_mul_right _ (len.trans (input_row_count initial old om)))
  have count : current.length≤n := bound.row_count.trans (length_le_length_encList V initial)
  have out := (length_encList_le V current rowBound).trans (Nat.mul_le_mul_right _ count)
  change (Vs current).length ≤ n*(2*rowCap n+1) at out
  change (Vs current).length+1 ≤ n*(2*rowCap n+1)+1
  exact Nat.add_le_add_right out 1

theorem reachable_size (initial : System) (n : Nat) :
    (R (tick^[n] (some initial))).length ≤ storageCap (Vs initial).length := by
  cases h : tick^[n] (some initial) with
  | none => simp [encOption_none]
  | some current =>
    rw [encOption_some,List.length_cons]
    exact bounded_size initial current (reachable_bounded initial n current h)

private theorem storage_poly : PolyBounded (fun vs : System=>(Vs vs).length)
    (fun vs=>storageCap (Vs vs).length) := by
  unfold storageCap rowCap
  have n : PolyBounded (fun vs : System=>(Vs vs).length) (fun vs=>(Vs vs).length) := .self
  let r := n.mul (((PolyBounded.const 2).mul (((PolyBounded.const 4).mul n).add (.const 3))).add (.const 1))
  exact (n.mul (((PolyBounded.const 2).mul r).add (.const 1))).add (.const 1)

attribute [local irreducible] tick names in
theorem close_poly : ComputableInPolyTime close Vs R :=
  ComputableInPolyTime.iterate (count:=fun vs=>(names vs).length+1) (init:=some) (step:=tick)
    (unary_add' ((length_list N).comp names_poly) (const 1)) (optionSome Vs) tick_poly storage_poly
    (fun vs n _=>reachable_size vs n)

#print axioms bounded_size
#print axioms reachable_size
#print axioms close_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Feedback

