import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorProgressionSolver
import ResidualSignedSingleSlack

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.LinearAlgebra
open scoped Matrix BigOperators
open Matrix
open Gram (Vector)
set_option maxHeartbeats 3000000

abbrev System := List Vector
abbrev Words := List (List ℚ)
abbrev Satisfies (vs : System) (a : Nat→Bool) := ∀ v∈vs,Gram.read a v=0

def names (vs : System) : List Nat := (vs.flatMap TallyProject.names).dedup

theorem names_cover (vs : System) (v : Vector) (vm : v∈vs) : TallyProject.names v⊆names vs :=
  fun _ xm=>List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨v,vm,xm⟩)

abbrev table (vs : System) : RatTable :=
  ⟨vs.length,(names vs).length,vs.map fun v=>(names vs).map fun x=>(JointReach.coeffAt v x:ℚ)⟩

abbrev Vec (vs : System) := Fin (names vs).length→ℚ

def values (vs : System) (a : Nat→Bool) : Vec vs :=
  fun j=>(Gram.spinVal (a (names vs)[j.val]):ℚ)

theorem table_entry (vs : System) (i : Fin vs.length) (j : Fin (names vs).length) :
    (table vs).toMatrix i j=(JointReach.coeffAt vs[i.val] (names vs)[j.val]:ℚ) := by
  have read : (vs.map fun v=>(names vs).map fun x=>(JointReach.coeffAt v x:ℚ)).getD i.val [] =
      (names vs).map fun x=>(JointReach.coeffAt vs[i.val] x:ℚ) := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using i.isLt),List.getElem_map]
  change ((vs.map fun v=>(names vs).map fun x=>(JointReach.coeffAt v x:ℚ)).getD i.val []).getD j.val 0=_
  rw [read,List.getD_eq_getElem _ _ (by simpa only [List.length_map] using j.isLt),List.getElem_map]

theorem dot_read (vs : System) (a : Nat→Bool) (v : Vector) (vm : v∈vs) :
    (∑ j : Fin (names vs).length,(JointReach.coeffAt v (names vs)[j.val]:ℚ)*values vs a j)=(Gram.read a v:ℚ) := by
  have intEq : (∑ j : Fin (names vs).length,JointReach.coeffAt v (names vs)[j.val]*
      Gram.spinVal (a (names vs)[j.val]))=Gram.read a v := by
    let f := fun x=>JointReach.coeffAt v x*Gram.spinVal (a x)
    change (∑ j : Fin (names vs).length,f (names vs)[j.val])=_
    rw [←List.sum_ofFn, List.ofFn_getElem_eq_map]
    exact JointReach.read_reindex v (names vs) (List.nodup_dedup _) (names_cover vs v vm) a
  unfold values
  exact_mod_cast intEq

theorem kernel_exact (vs : System) (a : Nat→Bool) :
    values vs a ∈ LinearMap.ker (table vs).toMatrix.mulVecLin ↔ Satisfies vs a := by
  have atRow (i : Fin vs.length) :
      (table vs).toMatrix.mulVec (values vs a) i=(Gram.read a vs[i.val]:ℚ) := by
    simp only [Matrix.mulVec,dotProduct]
    exact (Finset.sum_congr rfl (fun j _=>congrArg (·*values vs a j) (table_entry vs i j))).trans
      (dot_read vs a _ (List.getElem_mem i.isLt))
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,funext_iff]
  constructor
  · intro zero v vm
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem vm
    have z := (atRow ⟨i,hi⟩).symm.trans (zero ⟨i,hi⟩)
    change (Gram.read a vs[i]:ℚ)=0 at z
    exact_mod_cast z
  · intro zero i
    rw [atRow]
    change (Gram.read a vs[i.val]:ℚ)=0
    exact_mod_cast zero _ (List.getElem_mem i.isLt)

def basis (vs : System) : Words := ratKernelBasis (table vs)

def coord (w : List ℚ) (i : Nat) : ℚ := w.getD i 0

def linearRelation (bs : Words) (i j : Nat) (u v : ℚ) : Bool :=
  bs.all fun w=> u*coord w i == v*coord w j

theorem relation_exact (vs : System) (i j : Fin (names vs).length) (u v : ℚ) :
    linearRelation (basis vs) i j u v=true↔
      ∀ x∈LinearMap.ker (table vs).toMatrix.mulVecLin,u*x i=v*x j := by
  let read : Vec vs→ₗ[ℚ]ℚ := u • LinearMap.proj i-v • LinearMap.proj j
  have span := SignedKernelAutarky.SingleSlack.span_kernel_words (table vs)
  change Submodule.span ℚ (Set.range (fun k : Fin (basis vs).length=>fun j : Fin (names vs).length=>
    coord (basis vs)[k.val] j.val))=LinearMap.ker (table vs).toMatrix.mulVecLin at span
  rw [←span]
  constructor
  · intro good
    have contain : Submodule.span ℚ
        (Set.range (fun k : Fin (basis vs).length=>fun j : Fin (names vs).length=>coord (basis vs)[k.val] j.val))≤LinearMap.ker read := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      apply LinearMap.mem_ker.mpr
      change u*coord (basis vs)[k.val] i.val-v*coord (basis vs)[k.val] j.val=0
      exact sub_eq_zero.mpr (beq_iff_eq.mp (List.all_eq_true.mp good _ (List.getElem_mem k.isLt)))
    intro x xm
    have z := LinearMap.mem_ker.mp (contain xm)
    change u*x i-v*x j=0 at z
    exact sub_eq_zero.mp z
  · intro eq
    apply List.all_eq_true.mpr
    intro w wm
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem wm
    exact beq_iff_eq.mpr (eq _ (Submodule.subset_span (Set.mem_range_self (⟨k,hk⟩ : Fin (basis vs).length))))

def zeroColumn (bs : Words) (i : Nat) : Bool := bs.all fun w=>coord w i==0

theorem zero_exact (vs : System) (i : Fin (names vs).length) :
    zeroColumn (basis vs) i=true↔∀ x∈LinearMap.ker (table vs).toMatrix.mulVecLin,x i=0 := by
  have eq := relation_exact vs i i 1 0
  simpa [linearRelation,zeroColumn] using eq

def same (bs : Words) (i j : Nat) : Bool := linearRelation bs i j 1 1

def opposite (bs : Words) (i j : Nat) : Bool := linearRelation bs i j 1 (-1)

def badPair (bs : Words) (i j : Nat) : Bool :=
  bs.any fun w=> !(coord w i==coord w j) && !(coord w i== -(coord w j)) &&
    linearRelation bs i j (coord w j) (coord w i)

theorem bad_pair_sound (vs : System) (i j : Fin (names vs).length) (a : Nat→Bool) (fit : Satisfies vs a) :
    badPair (basis vs) i j=false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨w,wm,check⟩ := List.any_eq_true.mp bad
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at check
  obtain ⟨⟨unequal,unopposed⟩,relation⟩ := check
  have eq := (relation_exact vs i j _ _).mp relation _ ((kernel_exact vs a).mpr fit)
  unfold values at eq
  cases hi : a (names vs)[i.val] <;> cases hj : a (names vs)[j.val] <;>
    simp [Gram.spinVal,hi,hj] at eq <;> first | exact unequal (by linarith) | exact unopposed (by linarith)

def bad (bs : Words) (n : Nat) : Bool :=
  (List.range n).any fun i=>zeroColumn bs i || (List.range n).any fun j=>badPair bs i j

theorem bad_reject (vs : System) (hit : bad (basis vs) (names vs).length=true) :
    ¬∃ a,Satisfies vs a := by
  rintro ⟨a,fit⟩
  obtain ⟨i,im,check⟩ := List.any_eq_true.mp hit
  have hi := List.mem_range.mp im
  rcases Bool.or_eq_true_iff.mp check with zero|pair
  · have eq := (zero_exact vs ⟨i,hi⟩).mp zero _ ((kernel_exact vs a).mpr fit)
    change (Gram.spinVal (a (names vs)[i]):ℚ)=0 at eq
    cases h : a (names vs)[i] <;> simp [Gram.spinVal,h] at eq
  · obtain ⟨j,jm,proof⟩ := List.any_eq_true.mp pair
    rw [bad_pair_sound vs ⟨i,hi⟩ ⟨j,List.mem_range.mp jm⟩ a fit] at proof
    contradiction

#print axioms dot_read
#print axioms kernel_exact
#print axioms relation_exact
#print axioms zero_exact
#print axioms bad_pair_sound
#print axioms bad_reject

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel

