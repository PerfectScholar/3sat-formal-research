import SharedCofactorSearch
import SharedCofactorSearchDomain

namespace CanonicalResidual.Coverage.SharedCofactorFold.SearchFixture

open Cslib.Logic.PL Cslib.Complexity
open ThreeGroupsOneException (Formula)

theorem target : Search.Target formula :=
  ⟨⟨fixed_366,actual_368⟩,12,part,rfl,clean,width⟩

/-- Only `formula` is passed to the tested implementation. Neither `12` nor
`part` is passed as a proposal. -/
theorem automatically_finds : Search.run formula = some (12,folded part) := by
  decide +kernel

theorem progress : (folded part).numVars = 12 ∧
    (encCNF (folded part)).length < (encCNF formula).length := by
  decide +kernel

theorem nonempty_target : ∃ f : Formula, Search.Target f ∧ ∃ o, Search.run f = some o :=
  ⟨formula,target,(12,folded part),automatically_finds⟩

end CanonicalResidual.Coverage.SharedCofactorFold.SearchFixture

#print axioms CanonicalResidual.Coverage.SharedCofactorFold.SearchFixture.nonempty_target
