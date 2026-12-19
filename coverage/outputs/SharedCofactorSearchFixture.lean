import SharedCofactorChecked

namespace CanonicalResidual.Coverage.SharedCofactorFold.SearchFixture

open Cslib.Logic.PL ProjectionWidth SemanticSupport
open SharedCofactorFold

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

/-- Embed the two guarded branches into the existing rows. The common tail
is already a binary consequence in the base and the two private tails
are genuinely distinct. Only the pivot is a fresh name. -/
def shared : Clause Nat := [(0,false),(10,false)]
def part : Parts := ((FourColumnDisjointExceptions.formula,[shared]),
  ([(0,true),(1,true)],[(0,true),(2,true)]))
def formula : CNF Nat := source 12 part
def core : CNF Nat := FourColumnDisjointExceptions.core
def rows : CNF Nat := FourColumnDisjointExceptions.rows ++
  (guarded 12 true ([shared] ++ [part.2.1]) ++ guarded 12 false ([shared] ++ [part.2.2]))

def signedTable : CNF Nat := core ++ (List.range 13).map (fun v => [(v,true),(v,false)])

theorem counts : formula.numVars = 13 ∧ formula.length = 15 ∧ (folded part).length = 13 :=
  by decide +kernel

theorem clean : Clean 12 part := by unfold Clean; decide +kernel

theorem width : ∀ r ∈ folded part, r.length ≤ 3 := by
  have pass : PairLearning.widthCheck (folded part) = true := by decide +kernel
  exact (PairLearning.widthCheck_iff _).mp pass

theorem raw_matcher_declines : ChoiceRelaxation.preferred signedTable rows = none := by decide +native
theorem raw_fallback_declines : ChoiceHelly.run signedTable rows = none := by decide +native

end CanonicalResidual.Coverage.SharedCofactorFold.SearchFixture
