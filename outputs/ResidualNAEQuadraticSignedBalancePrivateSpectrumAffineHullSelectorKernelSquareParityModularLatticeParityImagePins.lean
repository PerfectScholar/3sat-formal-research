import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeParityImage

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
set_option maxHeartbeats 3000000

theorem pin_image_exact (n : Nat) (rs : Rows) (i : Nat) (b : Int) (a : Nat→Bool) (hi : i<n) :
    (integerBoard n (coordinateRow n i b::rs)).Holds a↔
      ∃ z : Nat→Int,Dyadic.Matches z a∧z i=b∧∀ r∈rs,value n r z=r.2 := by
  rw [integer_board_exact]
  constructor
  · rintro ⟨z,matchZ,fit⟩
    have h := fit _ List.mem_cons_self
    rw [coordinate_value n i b z hi] at h
    exact ⟨z,matchZ,h,fun r rm=>fit r (List.mem_cons_of_mem _ rm)⟩
  · rintro ⟨z,matchZ,eq,fit⟩
    refine ⟨z,matchZ,fun r rm=>?_⟩
    rcases List.mem_cons.mp rm with h|h
    · subst r
      rw [coordinate_value n i b z hi]
      exact eq
    · exact fit r h

theorem translate_value (n : Nat) (r : Row) (d : Int) (z x y : Nat→Int) :
    value n r (fun j=>z j+d*(x j-y j))=value n r z+d*(value n r x-value n r y) := by
  unfold value
  rw [←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem exact_pin_adjust (n : Nat) (rs : Rows) (i : Nat) (b : Int) (a : Nat→Bool)
    (zero : integerProbe n rs i 0=true) (one : integerProbe n rs i 1=true) (hi : i<n)
    (base : liftParity n rs a) (compat : Int.ModEq 2 (PrimitiveModFour.truth (a i)) b) :
    ∃ z : Nat→Int,Dyadic.Matches z a∧z i=b∧∀ r∈rs,value n r z=r.2 := by
  obtain ⟨x0,p0,fit0⟩ := (integer_probe_exact n rs i 0 hi).mp zero
  obtain ⟨x1,p1,fit1⟩ := (integer_probe_exact n rs i 1 hi).mp one
  obtain ⟨z,matchZ,fit⟩ := base
  let d := b-z i
  let w := fun j=>z j+d*(x1 j-x0 j)
  have delta : (2:Int)∣d := Int.modEq_iff_dvd.mp ((matchZ i).trans compat)
  obtain ⟨q,eq⟩ := delta
  refine ⟨w,fun j=>?_,?_,fun r rm=>?_⟩
  · apply Int.ModEq.trans _ (matchZ j)
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-q*(x1 j-x0 j),?_⟩
    dsimp [w]
    rw [eq]
    ring
  · dsimp [w,d]
    rw [p0,p1]
    ring
  · change value n r (fun j=>z j+d*(x1 j-x0 j))=r.2
    rw [translate_value,fit r rm,fit1 r rm,fit0 r rm]
    ring

theorem pin_image_collapse (n : Nat) (rs : Rows) (i : Nat) (b : Int) (a : Nat→Bool)
    (zero : integerProbe n rs i 0=true) (one : integerProbe n rs i 1=true) (hi : i<n) :
    (integerBoard n (coordinateRow n i b::rs)).Holds a↔
      (integerBoard n rs).Holds a∧Int.ModEq 2 (PrimitiveModFour.truth (a i)) b := by
  rw [pin_image_exact n rs i b a hi,integer_board_exact]
  constructor
  · rintro ⟨z,matchZ,eq,fit⟩
    refine ⟨⟨z,matchZ,fit⟩,?_⟩
    exact (eq ▸ (matchZ i).symm : Int.ModEq 2 (PrimitiveModFour.truth (a i)) b)
  · rintro ⟨base,compat⟩
    exact exact_pin_adjust n rs i b a zero one hi base compat

theorem coeff_sum (xs : List Int) :
    (∑ i∈Finset.range xs.length,xs.getD i 0)=xs.sum := by
  calc
    _ = ∑ i : Fin xs.length,xs[i.val] := by
      rw [←Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      rw [List.getD_eq_getElem _ _ i.isLt]
    _ = _ := by
      rw [←List.sum_ofFn]
      simp

theorem complement_value (n : Nat) (r : Row) (z : Nat→Int) :
    value n r (fun i=>1-z i)=(∑ i∈Finset.range n,coeff r i)-value n r z := by
  unfold value
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem compiled_row_complement (ns : List Nat) (v : Gram.Vector) (z : Nat→Int)
    (fit : value ns.length (Precision.compileRow ns v) z=(Precision.compileRow ns v).2) :
    value ns.length (Precision.compileRow ns v) (fun i=>1-z i)=(Precision.compileRow ns v).2 := by
  let xs := Precision.dense ns v
  have len : xs.length=ns.length := by simp [xs,Precision.dense]
  by_cases even : xs.sum%2=0
  · change value ns.length (if xs.sum%2=0 then (xs,xs.sum/2) else ([],1)) z=
      (if xs.sum%2=0 then (xs,xs.sum/2) else ([],1)).2 at fit
    rw [ite_eq_left even] at fit
    change value ns.length (if xs.sum%2=0 then (xs,xs.sum/2) else ([],1)) (fun i=>1-z i)=
      (if xs.sum%2=0 then (xs,xs.sum/2) else ([],1)).2
    rw [ite_eq_left even,complement_value,fit]
    have sum := coeff_sum xs
    rw [len] at sum
    change (∑ i∈Finset.range ns.length,xs.getD i 0)-xs.sum/2=xs.sum/2
    rw [sum]
    omega
  · change value ns.length (if xs.sum%2=0 then (xs,xs.sum/2) else ([],1)) z=
      (if xs.sum%2=0 then (xs,xs.sum/2) else ([],1)).2 at fit
    rw [ite_eq_right even] at fit
    simp [value,coeff] at fit

theorem compile_complement (vs : System) (z : Nat→Int)
    (fit : ∀ r∈Precision.compile vs,value (names vs).length r z=r.2) :
    ∀ r∈Precision.compile vs,value (names vs).length r (fun i=>1-z i)=r.2 := by
  intro r rm
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp rm
  exact compiled_row_complement _ _ z (fit _ (List.mem_map_of_mem vm))

theorem compiled_pin_symmetry (vs : System) (i : Nat) (hi : i<(names vs).length) :
    integerProbe (names vs).length (Precision.compile vs) i 0=
      integerProbe (names vs).length (Precision.compile vs) i 1 := by
  apply Bool.eq_iff_iff.mpr
  rw [integer_probe_exact _ _ _ _ hi,integer_probe_exact _ _ _ _ hi]
  constructor
  · rintro ⟨z,z0,fit⟩
    exact ⟨fun j=>1-z j,by simp [z0],compile_complement vs z fit⟩
  · rintro ⟨z,z1,fit⟩
    exact ⟨fun j=>1-z j,by simp [z1],compile_complement vs z fit⟩

theorem compiled_pin_collapse (vs : System) (i : Nat) (hi : i<(names vs).length) (b : Int)
    (a : Nat→Bool) (zero : integerProbe (names vs).length (Precision.compile vs) i 0=true) :
    (integerBoard (names vs).length (coordinateRow (names vs).length i b::Precision.compile vs)).Holds a↔
      (integerBoard (names vs).length (Precision.compile vs)).Holds a∧
        Int.ModEq 2 (PrimitiveModFour.truth (a i)) b := by
  have one := (compiled_pin_symmetry vs i hi).symm.trans zero
  exact pin_image_collapse _ _ _ _ _ zero one hi

#print axioms pin_image_exact
#print axioms exact_pin_adjust
#print axioms pin_image_collapse
#print axioms compiled_row_complement
#print axioms compile_complement
#print axioms compiled_pin_symmetry
#print axioms compiled_pin_collapse

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

