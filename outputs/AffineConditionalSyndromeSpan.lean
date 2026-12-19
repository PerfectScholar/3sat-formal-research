import AffineConditionalHittingOneHot
import CslibFrontier.Foundations.Data.BitString.List.Operations
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.FieldTheory.Finiteness

/-! A suffix span is tested by solving for Boolean coefficients of its columns. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.BitString
open scoped BigOperators

abbrev Bits := List Bool
abbrev Options := List Bits
abbrev Blocks := List Options

def span (m : Nat) (vectors : Options) : Submodule Bool (BitString m) :=
  Submodule.span Bool (Set.range fun j : Fin vectors.length => ofList m vectors[j])

theorem span_mono (m : Nat) {xs ys : Options} (sub : xs ⊆ ys) : span m xs ≤ span m ys := by
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  obtain ⟨i,inside,equal⟩ := List.mem_iff_getElem.mp (sub (List.getElem_mem j.isLt))
  exact ⟨⟨i,inside⟩,congrArg (ofList m) equal⟩

theorem own_span (m : Nat) {xs : Options} {x : Bits} (used : x ∈ xs) : ofList m x ∈ span m xs := by
  apply Submodule.subset_span
  obtain ⟨i,inside,equal⟩ := List.mem_iff_getElem.mp used
  exact ⟨⟨i,inside⟩,congrArg (ofList m) equal⟩

def activeColumns (vs : Options) (i : Nat) : List Nat :=
  ((vs.zipIdx).filter fun p => p.1.getD i false).map Prod.snd

def spanSystem (vs : Options) (b : Bits) : XORSAT.System :=
  b.zipIdx.map fun p => ⟨activeColumns vs p.2,p.1⟩

def inSpan (vs : Options) (b : Bits) : Bool := XORSAT.solve (spanSystem vs b)

private theorem filtered_read (a : Nat → Bool) (i : Nat) (ps : List (Bits × Nat)) :
    (((ps.filter fun p => p.1.getD i false).map Prod.snd).map a).sum =
      (ps.map (fun p => if p.1.getD i false then a p.2 else 0)).sum := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    cases read : p.1.getD i false <;>
      simp only [List.filter_cons,read,Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.sum_cons,ih,zero_add]

private theorem zipIdx_eq_ofFn {α : Type} (xs : List α) :
    xs.zipIdx = List.ofFn (fun j : Fin xs.length => (xs[j],j.val)) := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp

private theorem active_read (vs : Options) (a : Nat → Bool) {m : Nat} (i : Fin m) :
    ((activeColumns vs i).map a).sum =
      (∑ j : Fin vs.length, a j.val • ofList m vs[j]) i := by
  rw [activeColumns,filtered_read,zipIdx_eq_ofFn,List.map_ofFn,List.sum_ofFn,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change (if vs[j].getD i.val false then a j.val else 0) =
    a j.val * vs[j].getD i.val false
  cases vs[j].getD i.val false <;> cases a j.val <;> rfl

private theorem system_reads (vs : Options) (b : Bits) (a : Nat → Bool) :
    (spanSystem vs b).Holds a ↔
      (∑ j : Fin vs.length, a j.val • ofList b.length vs[j]) = ofList b.length b := by
  rw [funext_iff]
  simp only [spanSystem,AffineSystem.Holds,List.forall_mem_map]
  constructor
  · intro rows i
    have listed : (b[i],i.val) ∈ b.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (by simp)
    have proof := rows _ listed
    change ((activeColumns vs i.val).map a).sum = b[i] at proof
    rw [← active_read,ofList,List.getD_eq_getElem _ _ i.isLt]
    exact proof
  · intro coords p used
    have atIndex := List.mem_zipIdx_iff_getElem?.mp used
    have inside : p.2 < b.length := ((List.getElem?_eq_some_iff.mp atIndex).choose)
    let i : Fin b.length := ⟨p.2,inside⟩
    have proof := coords i
    rw [← active_read] at proof
    rw [ofList,List.getD_eq_getElem _ _ inside] at proof
    have bit : b[i] = p.1 := by simpa [i,List.getElem?_eq_getElem inside] using atIndex
    exact proof.trans bit

theorem inSpan_exact (vs : Options) (b : Bits) :
    inSpan vs b = true ↔ ofList b.length b ∈ span b.length vs := by
  rw [inSpan,XORSAT.solve_eq_true_iff,span,Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a,held⟩
    exact ⟨fun j => a j.val,(system_reads ..).mp held⟩
  · rintro ⟨c,eq⟩
    let a : Nat → Bool := fun j => if h : j < vs.length then c ⟨j,h⟩ else false
    refine ⟨a,(system_reads ..).mpr ?_⟩
    simpa only [a,dite_eq_left (Fin.isLt _)] using eq

end BooleanWitnessAlgebra.Conditional.Syndrome
