import ResidualPivotChainClosure
import ResidualNAEPairFree

/-! Signed incidence gives an order-independent obstruction to the pivot test. -/
namespace CanonicalResidual.BoundedPivot

open Cslib.Logic.PL

def signedRows (f : CNF Nat) (v : Nat) (b : Bool) : CNF Nat :=
  f.filter fun r => decide ((v,b) ∈ r)

private theorem touches_iff (v : Nat) (r : Clause Nat) :
    PairProjection.touches (v,v) r = true ↔ (v,true) ∈ r ∨ (v,false) ∈ r := by
  constructor
  · intro hit
    obtain ⟨⟨w,b⟩, mem, e⟩ := List.any_eq_true.mp hit
    have same : w = v := by simpa using e
    subst w
    cases b
    · exact Or.inr mem
    · exact Or.inl mem
  · intro yes
    rcases yes with ht | hf
    · exact List.any_eq_true.mpr ⟨(v,true),ht,by simp⟩
    · exact List.any_eq_true.mpr ⟨(v,false),hf,by simp⟩

theorem phase_length_of_clean (p : Input) (b : Bool)
    (clean : ∀ r ∈ p.1, ¬ ((p.2,true) ∈ r ∧ (p.2,false) ∈ r)) :
    (phase p b).length = (signedRows p.1 p.2 (!b)).length := by
  unfold phase CNF.restrict signedRows localRows PairProjection.localRows endpoints
  simp only [List.length_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro r hr
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, touches_iff]
  have no := clean r hr
  cases b <;> simp only [Bool.not_true, Bool.not_false] <;> tauto

theorem local_length_of_clean (p : Input)
    (clean : ∀ r ∈ p.1, ¬ ((p.2,true) ∈ r ∧ (p.2,false) ∈ r)) :
    (localRows p).length = (signedRows p.1 p.2 true).length + (signedRows p.1 p.2 false).length := by
  let test := fun r : Clause Nat => decide ((p.2,true) ∈ r)
  have partition := List.length_eq_countP_add_countP (l := localRows p) test
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at partition
  have keep (b : Bool) : ((localRows p).filter (fun r => decide ((p.2,b) ∈ r))) = signedRows p.1 p.2 b := by
    unfold localRows PairProjection.localRows endpoints signedRows
    rw [List.filter_filter]
    apply List.filter_congr
    intro r _hr
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, touches_iff]
    cases b <;> tauto
  have other : ((localRows p).filter fun r => decide (¬ test r = true)) =
      (localRows p).filter (fun r => decide ((p.2,false) ∈ r)) := by
    apply List.filter_congr
    intro r hr
    obtain ⟨listed,touches⟩ := List.mem_filter.mp hr
    have cover := (touches_iff p.2 r).mp touches
    have no := clean r listed
    rw [Bool.eq_iff_iff]
    simp only [test, decide_eq_true_eq]
    tauto
  rw [other, keep false] at partition
  change (localRows p).length = ((localRows p).filter (fun r => decide ((p.2,true) ∈ r))).length +
    (signedRows p.1 p.2 false).length at partition
  rwa [keep true] at partition

theorem reject_of_two_each (p : Input)
    (clean : ∀ r ∈ p.1, ¬ ((p.2,true) ∈ r ∧ (p.2,false) ∈ r))
    (pos : 2 ≤ (signedRows p.1 p.2 true).length) (neg : 2 ≤ (signedRows p.1 p.2 false).length) :
    admissible p = false := by
  have split := local_length_of_clean p clean
  have mul := Nat.add_le_mul pos neg
  have notSmaller : ¬ ((phase p false).length * (phase p true).length < (localRows p).length) := by
    rw [phase_length_of_clean p false clean, phase_length_of_clean p true clean, split]
    exact Nat.not_lt_of_ge mul
  simp [admissible, notSmaller]

theorem no_pivot_of_two_each (f : CNF Nat)
    (clean : ∀ v, ∀ r ∈ f, ¬ ((v,true) ∈ r ∧ (v,false) ∈ r))
    (count : ∀ v ∈ f.vars, ∀ b, 2 ≤ (signedRows f v b).length) : pick f = none := by
  unfold pick
  apply List.find?_eq_none.mpr
  intro v hv
  rw [reject_of_two_each (f,v) (clean v) (count v hv true) (count v hv false)]
  decide

end CanonicalResidual.BoundedPivot

namespace CanonicalResidual.PivotChainClosure

open Cslib.Logic.PL

theorem fixed_of_two_each (f : CNF Nat) (free : NAEChain.Rewrite.TernaryPairFree f)
    (clean : ∀ v, ∀ r ∈ f, ¬ ((v,true) ∈ r ∧ (v,false) ∈ r))
    (count : ∀ v ∈ f.vars, ∀ b, 2 ≤ (BoundedPivot.signedRows f v b).length) : fixed f :=
  ⟨BoundedPivot.no_pivot_of_two_each f clean count, NAEChain.Rewrite.locate_none_of_pairFree free⟩

end CanonicalResidual.PivotChainClosure

#print axioms CanonicalResidual.BoundedPivot.reject_of_two_each
#print axioms CanonicalResidual.PivotChainClosure.fixed_of_two_each
