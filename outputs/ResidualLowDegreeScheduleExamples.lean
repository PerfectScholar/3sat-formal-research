import ResidualLowDegreeScheduleNative

namespace CanonicalResidual.LowDegreeProjection.Examples

open Cslib.Logic.PL DistinctSupports
open SingletonScope (neighbors low normalize)

private def link (v w : Nat) : CNF Nat := [[(v,false),(w,true)],[(v,true),(w,false)]]

private def tails : CNF Nat := link 0 3 ++ link 1 4 ++ link 2 5

private def core : Clause Nat := [(0,true),(1,true),(2,true)]

private def positive : CNF Nat := core :: tails

private def cube : CNF Nat := TwoTerminal.bits.flatMap fun p =>
  [[(0,p.1),(1,p.2),(2,false)],[(0,p.1),(1,p.2),(2,true)]]

private def negative : CNF Nat := cube ++ tails

private theorem singleton_declines {f : CNF Nat} (hr : core ∈ normalize f)
    (n0 : low (normalize f) 0 = false) (n1 : low (normalize f) 1 = false)
    (n2 : low (normalize f) 2 = false) : SingletonScope.run f = none := by
  cases h : SingletonScope.run f with
  | none => rfl
  | some b =>
    obtain ⟨scope,cover⟩ := (SingletonScope.run_finishes_iff f).mp (by simp [h])
    obtain ⟨v,used,small⟩ := SingletonScope.criterion_of_covered cover core hr (by decide)
    rw [core,support_triple] at used
    simp only [Finset.mem_insert,Finset.mem_singleton] at used
    rcases used with rfl | rfl | rfl <;> simp_all

theorem leaf_reveals :
    low (normalize positive) 0 = false ∧ pick (normalize positive) = some 3 ∧
      low (step (normalize positive)) 0 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem obtains_both_decisions :
    SingletonScope.run positive = none ∧ SingletonScope.run negative = none ∧
      run positive = some true ∧ run negative = some false := by
  refine ⟨singleton_declines (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    singleton_declines (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),?_⟩
  decide +kernel

end CanonicalResidual.LowDegreeProjection.Examples
