import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPinsControls
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
set_option maxHeartbeats 3000000

abbrev Point := List Bool
abbrev Points := List Point

def normalize (n : Nat) (p : Point) : Point := (List.range n).map (fun i=>p.getD i false)

def flip (n : Nat) (g p : Point) : Point :=
  (List.range n).map (fun i=>p.getD i false ^^ g.getD i false)

def expand (n : Nat) (p : Points) (g : Point) : Points := p++p.map (flip n g)

def orbit (n : Nat) (base : Point) (moves : Points) : Points :=
  moves.foldl (expand n) [normalize n base]

def augCell (n : Nat) (p : Point) (j : Nat) : Int :=
  if j<n then PrimitiveModFour.truth (p.getD j false) else 1

def augVec (R : Type*) [Ring R] (n : Nat) (p : Point) : Fin (n+1)→R :=
  fun j=>(augCell n p j.val:R)

def span (S R : Type*) [Ring S] [Ring R] [Module S R] (n : Nat) (ps : Points) :
    Submodule S (Fin (n+1)→R) :=
  Submodule.span S (Set.range (fun i : Fin ps.length=>augVec R n ps[i.val]))

abbrev qSpan (n : Nat) (ps : Points) := span ℚ ℚ n ps
abbrev mSpan (n m : Nat) (ps : Points) := span ℤ (ZMod m) n ps

theorem aug_gen (S R : Type*) [Ring S] [Ring R] [Module S R] (n : Nat) (ps : Points)
    (p : Point) (pm : p∈ps) : augVec R n p∈span S R n ps := by
  apply Submodule.subset_span
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp pm
  exact ⟨⟨i,hi⟩,congrArg (augVec R n) eq⟩

theorem span_le_of_points (S R : Type*) [Ring S] [Ring R] [Module S R] (n : Nat) (ps : Points)
    (M : Submodule S (Fin (n+1)→R)) (fit : ∀ p∈ps,augVec R n p∈M) :
    span S R n ps≤M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact fit _ (List.getElem_mem i.isLt)

theorem span_mono_points (S R : Type*) [Ring S] [Ring R] [Module S R] (n : Nat) (ps qs : Points)
    (sub : ps⊆qs) : span S R n ps ≤ span S R n qs :=
  span_le_of_points S R n ps _ (fun p pm=>aug_gen S R n qs p (sub pm))

theorem span_cons_le (S R : Type*) [Ring S] [Ring R] [Module S R] (n : Nat) (p : Point) (ps : Points)
    (fit : augVec R n p∈span S R n ps) : span S R n (p::ps)=span S R n ps := by
  apply le_antisymm
  · apply span_le_of_points
    intro q qm
    rcases List.mem_cons.mp qm with rfl|h
    · exact fit
    · exact aug_gen S R n ps q h
  · exact span_mono_points S R n ps (p::ps) (fun _ h=>List.mem_cons_of_mem _ h)

def flipMap (S R : Type*) [Ring S] [Ring R] [Module S R] (n : Nat) (g : Point) :
    (Fin (n+1)→R) →ₗ[S] (Fin (n+1)→R) where
  toFun x j := if j.val<n ∧ g.getD j.val false=true then x (Fin.last n)-x j else x j
  map_add' x y := by
    funext j
    by_cases h : j.val<n ∧ g.getD j.val false=true
    · simp only [ite_eq_left h,Pi.add_apply]
      abel
    · simp only [ite_eq_right h,Pi.add_apply]
  map_smul' c x := by
    funext j
    by_cases h : j.val<n ∧ g.getD j.val false=true
    · simp only [ite_eq_left h,Pi.smul_apply,RingHom.id_apply,smul_sub]
    · simp only [ite_eq_right h,Pi.smul_apply,RingHom.id_apply]

theorem flip_aug (S R : Type*) [Ring S] [Ring R] [Module S R] (n : Nat) (g p : Point) :
    flipMap S R n g (augVec R n p)=augVec R n (flip n g p) := by
  funext j
  by_cases hj : j.val<n
  · have atj : (flip n g p).getD j.val false=(p.getD j.val false ^^ g.getD j.val false) :=
      List.getD_map_range _ false hj
    change (if j.val<n ∧ g.getD j.val false=true then
      (augCell n p (Fin.last n).val:R)-(augCell n p j.val:R) else (augCell n p j.val:R))=
      (augCell n (flip n g p) j.val:R)
    have last : augCell n p (Fin.last n).val=1 := by simp [augCell]
    rw [last]
    simp only [augCell,hj,ite_true,atj,true_and]
    cases gb : g.getD j.val false <;> cases pb : p.getD j.val false <;>
      simp [PrimitiveModFour.truth]
  · simp [flipMap,augVec,augCell,hj]

theorem flip_mem_expanded (S R : Type*) [Ring S] [Ring R] [Module S R] (n : Nat) (g p : Point) (ps : Points)
    (fit : augVec R n p∈span S R n ps) : augVec R n (flip n g p)∈span S R n (expand n ps g) := by
  let f := flipMap S R n g
  have h := Submodule.mem_map_of_mem (f:=f) fit
  rw [show span S R n ps=Submodule.span S (Set.range (fun i : Fin ps.length=>augVec R n ps[i.val])) from rfl,
    Submodule.map_span] at h
  have le : Submodule.span S (f '' Set.range (fun i : Fin ps.length=>augVec R n ps[i.val]))≤
      span S R n (expand n ps g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    rw [show f (augVec R n ps[i.val])=augVec R n (flip n g ps[i.val]) from flip_aug S R n g _]
    exact aug_gen S R n _ _ (List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem i.isLt)))
  rw [←flip_aug S R n g p]
  exact le h

def Known (n m : Nat) (ps : Points) (p : Point) : Prop :=
  augVec ℚ n p∈qSpan n ps∧augVec (ZMod m) n p∈mSpan n m ps

def Represents (n m : Nat) (kept full : Points) : Prop :=
  kept⊆full∧∀ p∈full,Known n m kept p

theorem known_mono (n m : Nat) (ps qs : Points) (sub : ps⊆qs) (p : Point) :
    Known n m ps p→Known n m qs p := by
  rintro ⟨h,k⟩
  exact ⟨span_mono_points ℚ ℚ n ps qs sub h,span_mono_points ℤ (ZMod m) n ps qs sub k⟩

theorem represented_expand (n m : Nat) (kept full : Points) (g : Point) (rep : Represents n m kept full) :
    Represents n m (expand n kept g) (expand n full g) := by
  constructor
  · intro p pm
    rcases List.mem_append.mp pm with h|h
    · exact List.mem_append_left _ (rep.1 h)
    · obtain ⟨q,qm,rfl⟩ := List.mem_map.mp h
      exact List.mem_append_right _ (List.mem_map_of_mem (rep.1 qm))
  · intro p pm
    rcases List.mem_append.mp pm with h|h
    · exact known_mono n m kept _ (fun _ h=>List.mem_append_left _ h) p (rep.2 _ h)
    · obtain ⟨q,qm,rfl⟩ := List.mem_map.mp h
      exact ⟨flip_mem_expanded ℚ ℚ n g q kept (rep.2 q qm).1,
        flip_mem_expanded ℤ (ZMod m) n g q kept (rep.2 q qm).2⟩

def spanRows (n : Nat) (ps : Points) (p : Point) : Rows :=
  (List.range (n+1)).map (fun j=>(ps.map (fun q=>augCell n q j),augCell n p j))

theorem span_rows_entry (n : Nat) (ps : Points) (p : Point) (j : Nat) (hj : j<n+1) :
    (spanRows n ps p).getD j ([],0)=(ps.map (fun q=>augCell n q j),augCell n p j) :=
  List.getD_map_range _ _ hj

#print axioms span_cons_le
#print axioms flip_aug
#print axioms flip_mem_expanded
#print axioms represented_expand
#print axioms span_rows_entry

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit

