import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParitySaturationSolver

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Echelon

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.LinearAlgebra
open scoped BigOperators Matrix
open Matrix
open Gram (Vector Weight)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
set_option maxHeartbeats 2500000

abbrev rationalTable (vs : System) : RatTable := ratRref (table vs)

def rawRow (ns : List Nat) (r : List ℚ) : Vector := ns.zip (clearRow r)

def primitiveRow (ns : List Nat) (r : List ℚ) : Vector :=
  PrimitiveModFour.primitive (rawRow ns r)

def rows (vs : System) : System :=
  let m := rationalTable vs
  (List.range m.numRows).map fun i=>primitiveRow (names vs) (normalizedRatRow m i)

theorem raw_read (ns : List Nat) (r : List ℚ) (shape : r.length=ns.length) (a : Nat→Bool) :
    (Gram.read a (rawRow ns r):ℚ)=(rowDenomProd r:ℚ)*
      (∑ j : Fin ns.length,(r.getD j.val 0)*Gram.spinVal (a ns[j.val])) := by
  have width : (clearRow r).length=ns.length := by simp [clearRow,shape]
  have form : (rawRow ns r).map (Gram.entryValue a)=List.ofFn (fun j : Fin ns.length=>
      (clearRow r).getD j.val 0*Gram.spinVal (a ns[j.val])) := by
    apply List.ext_getElem
    · simp [rawRow,width]
    · intro i hi hj
      have h : i<ns.length := by simpa [rawRow,width] using hi
      rw [List.getElem_map,List.getElem_ofFn]
      simp only [rawRow,List.getElem_zip,Gram.entryValue]
      rw [List.getD_eq_getElem _ _ (width ▸ h)]
  rw [Gram.read,form,List.sum_ofFn,Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have jr : j.val<r.length := by simp [shape]
  have jc : j.val<(clearRow r).length := by simp [width]
  have coeff : ((clearRow r).getD j.val 0:ℚ)=(rowDenomProd r:ℚ)*r.getD j.val 0 := by
    rw [List.getD_eq_getElem _ _ jc,List.getD_eq_getElem _ _ jr]
    simp only [clearRow,List.getElem_map]
    exact cast_clearRow_mem (List.getElem_mem jr)
  rw [Int.cast_mul,coeff,mul_assoc]

theorem primitive_read (ns : List Nat) (r : List ℚ) (shape : r.length=ns.length) (a : Nat→Bool) :
    Gram.read a (primitiveRow ns r)=0↔
      (∑ j : Fin ns.length,(r.getD j.val 0)*(Gram.spinVal (a ns[j.val]):ℚ))=0 := by
  have eq := raw_read ns r shape a
  have pos : (rowDenomProd r:ℚ)≠0 := by exact_mod_cast (rowDenomProd_pos r).ne'
  have scale : (PrimitiveModFour.scale (rawRow ns r):Int)≠0 := by
    exact_mod_cast (PrimitiveModFour.scale_positive (rawRow ns r)).ne'
  have e := PrimitiveModFour.read_scaled a (rawRow ns r)
  change Gram.read a (rawRow ns r)=_ * Gram.read a (primitiveRow ns r) at e
  constructor
  · intro zero
    rw [zero,mul_zero] at e
    rw [e,Int.cast_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left pos
  · intro zero
    rw [zero,mul_zero] at eq
    have raw : Gram.read a (rawRow ns r)=0 := by exact_mod_cast eq
    rw [raw] at e
    exact (mul_eq_zero.mp e.symm).resolve_left scale

def pairing (vs : System) (a : Nat→Bool) : Vec vs →ₗ[ℚ] ℚ where
  toFun x := ∑ j,x j*values vs a j
  map_add' x y := by simp [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' k x := by simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

def echelonMatrix (vs : System) : Fin vs.length → Vec vs := (rationalTable vs).toMatrix

def sourceMatrix (vs : System) : Fin vs.length → Vec vs := (table vs).toMatrix

theorem row_span (vs : System) :
    Submodule.span ℚ (Set.range (echelonMatrix vs))=
      Submodule.span ℚ (Set.range (sourceMatrix vs)) := by
  exact (rationalElim_spec (table vs)).2.2.2.1

theorem zero_span (vs : System) (a : Nat→Bool) (fit : Satisfies vs a) :
    Submodule.span ℚ (Set.range (sourceMatrix vs))≤LinearMap.ker (pairing vs a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have live := (kernel_exact vs a).mpr fit
  have eq := LinearMap.mem_ker.mp live
  exact LinearMap.mem_ker.mpr (congrFun eq i)

theorem row_read (vs : System) (i : Fin vs.length) (a : Nat→Bool) :
    Gram.read a (primitiveRow (names vs) (normalizedRatRow (rationalTable vs) i.val))=0↔
      pairing vs a (echelonMatrix vs i)=0 := by
  let m := rationalTable vs
  have shape : (normalizedRatRow m i.val).length=(names vs).length := by simp [normalizedRatRow,m,ratRref,rationalElim]
  rw [primitive_read _ _ shape]
  have eq : (∑ j : Fin (names vs).length, (normalizedRatRow m i.val).getD j.val 0*values vs a j)=
      (∑ j : Fin (names vs).length,echelonMatrix vs i j*values vs a j) := by
    apply Finset.sum_congr rfl
    intro j _
    have jlt : j.val<m.numCols := j.isLt
    have read : (normalizedRatRow m i.val).getD j.val 0=m.entry i.val j.val := by
      rw [normalizedRatRow,List.getD_map_range _ 0 jlt]
    rw [read]
    rfl
  change _ = 0 ↔ (∑ j : Fin (names vs).length,echelonMatrix vs i j*values vs a j)=0
  rw [←eq]
  rfl

theorem rows_exact (vs : System) (a : Nat→Bool) : Satisfies (rows vs) a↔Satisfies vs a := by
  constructor
  · intro fit
    have span : Submodule.span ℚ (Set.range (echelonMatrix vs))≤LinearMap.ker (pairing vs a) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr ((row_read vs i a).mp (fit _ (List.mem_map_of_mem (List.mem_range.mpr i.isLt))))
    rw [row_span] at span
    apply (kernel_exact vs a).mp
    apply LinearMap.mem_ker.mpr
    funext i
    exact LinearMap.mem_ker.mp (span (Submodule.subset_span (Set.mem_range_self i)))
  · intro fit v vm
    obtain ⟨i,im,rfl⟩ := List.mem_map.mp vm
    let j : Fin vs.length := ⟨i,List.mem_range.mp im⟩
    apply (row_read vs j a).mpr
    have span := zero_span vs a fit
    rw [←row_span] at span
    exact LinearMap.mem_ker.mp (span (Submodule.subset_span (Set.mem_range_self j)))

theorem rows_names (vs : System) : names (rows vs)⊆names vs := by
  intro x xm
  obtain ⟨v,vm,here⟩ := List.mem_flatMap.mp (List.mem_dedup.mp xm)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp vm
  obtain ⟨p,pm,eq⟩ := List.mem_map.mp here
  obtain ⟨w,wm,rfl⟩ := List.mem_map.mp pm
  rcases w with ⟨y,z⟩
  exact eq ▸ (List.of_mem_zip wm).1

def augment (vs : System) : System := vs++rows vs

theorem augment_exact (vs : System) (a : Nat→Bool) : Satisfies (augment vs) a↔Satisfies vs a := by
  constructor
  · intro fit v vm
    exact fit v (List.mem_append_left _ vm)
  · intro fit v vm
    rcases List.mem_append.mp vm with orig|new
    · exact fit v orig
    · exact (rows_exact vs a).mpr fit v new

#print axioms raw_read
#print axioms primitive_read
#print axioms row_span
#print axioms zero_span
#print axioms row_read
#print axioms rows_exact
#print axioms rows_names
#print axioms augment_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Echelon




