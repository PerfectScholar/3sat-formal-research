import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorProgressionEnergy

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Progression

open CanonicalResidual.PhaseJoin.AffineRows (Eqn)
open Direction (TallyRow TallyState)
open Gram (Vector)
open WidePortObstruction.ParityRow (target)
open Factor (Domain Code factoredVector)
set_option maxHeartbeats 2500000

theorem unit_weight (xs : List Nat) : PrimitiveModFour.weightSum (AffineObservation.unitVector xs)=(xs.length:Int) := by
  simp [PrimitiveModFour.weightSum,AffineObservation.unitVector,List.map_map,Function.comp_def]

def parityBase (e : Eqn) : Int := 2*(target e.rhs:Int)-(e.vars.length:Int)

def paritySpan (e : Eqn) : Nat := (e.vars.length-target e.rhs)/2

def parityPossible (e : Eqn) : Bool := Decidable.decide (target e.rhs≤e.vars.length)

theorem parity_member (e : Eqn) (z : Int) :
    z∈(parityRow e).2↔
      -(e.vars.length:Int)≤z ∧ z≤(e.vars.length:Int) ∧
        (z+(e.vars.length:Int))%4=2*(target e.rhs:Int) := by
  change z∈(TallyProject.box e.vars.length).filter (TallyAffine.residue (AffineObservation.unitVector e.vars) e.rhs)↔_
  rw [List.mem_filter,TallyProject.box_exact,abs_le]
  simp only [TallyAffine.residue,unit_weight,beq_iff_eq]
  tauto

theorem parity_grid (e : Eqn) (valid : target e.rhs≤e.vars.length) (z : Int) :
    z∈(parityRow e).2↔z∈grid (parityBase e) 4 (paritySpan e) := by
  rw [parity_member,grid_exact]
  have small : target e.rhs≤1 := by cases e.rhs <;> decide
  unfold parityBase paritySpan
  constructor
  · rintro ⟨lo,hi,res⟩
    let q := (z+(e.vars.length:Int))/4
    have qnonneg : 0≤q := by dsimp [q]; omega
    have cast : (q.toNat:Int)=q := Int.toNat_of_nonneg qnonneg
    refine ⟨q.toNat,?_,?_⟩
    · dsimp [q] at cast
      omega
    · dsimp [q] at cast
      omega
  · rintro ⟨j,jm,eq⟩
    exact ⟨by omega,by omega,by omega⟩

theorem parity_empty (e : Eqn) (invalid : ¬target e.rhs≤e.vars.length) :
    (parityRow e).2=[] := by
  have small : target e.rhs≤1 := by cases e.rhs <;> decide
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z zm
  obtain ⟨lo,hi,res⟩ := (parity_member e z).mp zm
  omega

def parityCode (e : Eqn) : Code := (parityBase e,pieces 4 (paritySpan e))

theorem parity_recognized (e : Eqn) (valid : target e.rhs≤e.vars.length) :
    recognize (parityRow e).2=some (parityCode e) :=
  recognize_complete _ _ 4 _ (by decide) (parity_grid e valid)

def directParity (i : Nat) (e : Eqn) : List Vector :=
  let sourceRow : TallyRow := (AffineObservation.unitVector e.vars,[])
  if parityPossible e then [factoredVector i sourceRow (parityCode e)]
  else rowVectors i sourceRow

theorem direct_parity_exact (i : Nat) (e : Eqn) :
    directParity i e=row i (parityRow e) := by
  by_cases valid : target e.rhs≤e.vars.length
  · rw [row,parity_recognized e valid]
    simp [directParity,parityPossible,valid,factoredVector,sourceWeights,parityRow]
  · have empty := parity_empty e valid
    have eq : parityRow e=(AffineObservation.unitVector e.vars,[]) := Prod.ext rfl empty
    rw [eq]
    simp [directParity,parityPossible,valid,row,recognize,Factor.minimum,Factor.compactRow,Factor.recognize]

private theorem zip_offset {α : Type} (xs : List α) (k n : Nat) :
    (xs.zipIdx n).map (fun p=>(p.1,k+p.2))=xs.zipIdx (k+n) := by
  induction xs generalizing n with
  | nil => rfl
  | cons a as ih =>
    simp [List.zipIdx_cons,ih,Nat.add_assoc]

def directVectors (s : TallyState) : List Vector :=
  (s.2.zipIdx.flatMap fun p=>row p.2 p.1)++
    (s.1.zipIdx.flatMap fun p=>directParity (s.2.length+p.2) p.1)

theorem direct_vectors_exact (s : TallyState) : directVectors s=vectors s := by
  unfold directVectors vectors baseRows
  have offset := zip_offset s.1 s.2.length 0
  rw [Nat.add_zero] at offset
  rw [List.zipIdx_append,List.flatMap_append,Nat.zero_add,List.zipIdx_map,List.flatMap_map,←offset,
    List.flatMap_map]
  simp [direct_parity_exact]

#print axioms parity_member
#print axioms parity_grid
#print axioms parity_empty
#print axioms parity_recognized
#print axioms direct_parity_exact
#print axioms direct_vectors_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Progression

