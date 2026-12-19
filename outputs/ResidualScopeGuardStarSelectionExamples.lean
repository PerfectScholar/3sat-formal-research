import ResidualScopeGuardStarSelectionNative
import ResidualScopeGuardDiscoveredStarsExamples

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Selection.Examples

open Cslib.Logic.PL
open Discovered (base pending star eligible)
open GuardedCoreProjection (Projects)

abbrev crossing : CNF Nat := Discovered.Examples.input false

private theorem crossing_pivots : pivots crossing = crossing.distinctVars.filter ([0,1,2] : List Nat).contains :=
  Discovered.Examples.unprotected_pivot_filter

attribute [local irreducible] solve selectBoard pivots eligible Distributed.projectOne

private theorem crossing_two : ∀ r ∈ pending crossing, (choices (pivots crossing) r).length ≤ 2 := by
  rw [crossing_pivots]
  decide +kernel

private theorem crossing_plan : ∃ a, Valid crossing a := by
  refine ⟨fun v => v != 0,(board_exact crossing _).mp ?_⟩
  simp only [board,crossing_pivots]
  decide +kernel

theorem crossing_decided : Discovered.solve crossing = none ∧ solve crossing = some true := by
  refine ⟨Discovered.Examples.crossing_declines,?_⟩
  have width : ∀ r ∈ crossing, r.length ≤ 3 := by decide +kernel
  have available := (solve_iff_plan width crossing_two).mpr crossing_plan
  cases h : solve crossing with
  | none => simp [h] at available
  | some b =>
    have model : crossing.Satisfiable := ⟨fun v => v != 0,by decide +kernel⟩
    rw [(solve_exact h).mpr model]

private theorem eligible_of_positive {f : CNF Nat} {v : Nat}
    (off : (base f).distinctVars.contains v = false) (nonempty : (star f v).isEmpty = false)
    (shape : BatchBinary.shape (LocalBinary.start (star f v)) = true)
    (pivot : CommonPivot.common (LocalBinary.start (star f v)).2 v = true)
    (positive : ∀ r ∈ star f v, (v,true) ∈ r) : eligible f v = true := by
  have exactView (a : Nat → Bool) :
      CNF.eval a ([] : CNF Nat) = true ↔ Projects (star f v) (Discovered.exterior f v) a := by
    refine ⟨fun _ => ⟨Function.update a v true,?_,?_⟩,fun _ => rfl⟩
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),positive r hr,by simp⟩
    · intro w hw
      exact Function.update_of_ne (bne_iff_ne.mp (List.mem_filter.mp hw).2) true a
  have applied := Distributed.projectOne_complete (q := (star f v,Discovered.exterior f v))
    shape (Or.inr ⟨v,pivot⟩) (g := []) (fun _ used => (List.not_mem_nil used).elim) exactView
  simp only [eligible,off,nonempty,applied,Bool.not_false,Bool.true_and]

private def edge01 : Clause Nat := [(0,true),(1,true),(3,true)]
private def edge12 : Clause Nat := [(1,true),(2,true),(3,true)]
private def edge20 : Clause Nat := [(2,true),(0,true),(3,true)]
def odd : CNF Nat := [[(3,true),(3,false)],edge01,edge12,edge20]

private theorem good0 : eligible odd 0 = true :=
  eligible_of_positive (v := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem good1 : eligible odd 1 = true :=
  eligible_of_positive (v := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem good2 : eligible odd 2 = true :=
  eligible_of_positive (v := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem odd_pivots : pivots odd = odd.distinctVars.filter ([0,1,2] : List Nat).contains := by
  unfold pivots
  apply List.filter_congr
  intro v seen
  have finite : odd.distinctVars ⊆ [0,1,2,3] := by decide +kernel
  have hit := finite seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · exact good0.trans (by decide +kernel)
  · exact good1.trans (by decide +kernel)
  · exact good2.trans (by decide +kernel)
  · have guard : (base odd).distinctVars.contains 3 = true := by decide +kernel
    simp only [eligible,guard,Bool.not_true,Bool.false_and]
    decide +kernel

private theorem two_different {u v : Nat} {a : Nat → Bool} (different : u ≠ v) (rule : ExactlyOne [u,v] a) :
    a u ≠ a v := by
  intro same
  obtain ⟨w,listed,on,unique⟩ := rule
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl
  · exact different ((unique v (by simp) (same.symm.trans on)).symm)
  · exact different (unique u (by simp) (same.trans on))

theorem odd_no_plan : ¬ ∃ a, Valid odd a := by
  rintro ⟨a,valid⟩
  have q01 : choices (pivots odd) edge01 = [0,1] := by rw [odd_pivots]; decide +kernel
  have q12 : choices (pivots odd) edge12 = [1,2] := by rw [odd_pivots]; decide +kernel
  have q20 : choices (pivots odd) edge20 = [2,0] := by rw [odd_pivots]; decide +kernel
  have p := valid edge01 (by decide +kernel)
  have q := valid edge12 (by decide +kernel)
  have t := valid edge20 (by decide +kernel)
  rw [q01] at p
  rw [q12] at q
  rw [q20] at t
  have diff01 := two_different (by decide +kernel : (0 : Nat) ≠ 1) p
  have diff12 := two_different (by decide +kernel : (1 : Nat) ≠ 2) q
  have diff20 := two_different (by decide +kernel : (2 : Nat) ≠ 0) t
  cases u : a 0 <;> cases v : a 1 <;> cases w : a 2 <;> simp_all

theorem odd_control : solve odd = none ∧ odd.Satisfiable :=
  ⟨solve_declines_of_no_plan odd_no_plan,fun _ => true,by decide +kernel⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Selection.Examples
