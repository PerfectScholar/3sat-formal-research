import ResidualThreeLiteralClosureNative

namespace CanonicalResidual.ThreeLiteralClosure.Fixture

open Cslib.Logic.PL
open BoundedInputResolution (join opposite)

private def left : Clause := [(0,true),(1,true),(3,true)]
private def right : Clause := [(3,false),(1,true),(2,true)]
private def input : CNF Nat := [left,right]
private def result : Clause := [(0,true),(1,true),(2,true)]

theorem distinct_source_supports : DistinctSupports.DistinctThree input := by
  unfold DistinctSupports.DistinctThree
  decide +kernel

theorem ternary_recovered : result ∉ input ∧ result ∈ closure input := by
  refine ⟨by decide,?_⟩
  have a := original_in_closure (f := input) (r := left) (by decide) (by decide)
  have b := original_in_closure (f := input) (r := right) (by decide) (by decide)
  have h := closure_has_join (l := (3,true)) a b (by decide) (by decide) (by decide)
  exact h

end CanonicalResidual.ThreeLiteralClosure.Fixture
