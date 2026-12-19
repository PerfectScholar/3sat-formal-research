import ResidualScopeGuardComparable
import ResidualScopeGuardComponentExamples

/-! Comparable nonunit guards can share an exterior model despite three active keys. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardComparable.Examples

open Cslib.Logic.PL
open GuardComponents (Query)

def linked : CNF Nat :=
  [[(0,true),(3,true),(4,true)],
   [(1,true),(3,true),(4,true)],[(1,true),(3,true),(5,true)],
   [(2,true),(3,false)],[(2,true),(4,false)]]

def positive : Query := (linked,[0,1,2])

def negative : Query := (linked ++ [[(0,false)],[(2,false)]],[0,1,2])

set_option maxHeartbeats 1400000 in
theorem solves_linked :
    GuardPrivate.run positive = none ∧ attempt positive = some true := by
  decide +kernel

set_option maxHeartbeats 1400000 in
theorem refutes_linked :
    GuardPrivate.run negative = none ∧ attempt negative = some false := by
  decide +kernel

theorem rejects_three_way :
    compile GuardComponents.Examples.tripleQuery = none := by
  decide +kernel

def commonModel : Query := ([[(0,true),(3,true),(4,true)],
  [(1,true),(3,true),(5,true)],[(2,true),(3,true),(6,true)]],[0,1,2])

def pairInfo (q : Query) : List Record := table (cells (GuardComponents.splitRows q))

theorem same_pair_table : pairInfo commonModel = pairInfo GuardComponents.Examples.tripleQuery := by
  decide +kernel

theorem no_pair_table_decoder : ¬ ∃ predict : List Record → (Nat → Bool) → Bool,
    ∀ q : Query, narrow (GuardComponents.splitRows q) = true → ∀ x : Nat → Bool,
      predict (pairInfo q) x = true ↔ ∃ a, q.1.eval (blend q.2 x a) = true := by
  rintro ⟨predict,exactOn⟩
  let x : Nat → Bool := fun _ => false
  have yes : predict (pairInfo commonModel) x = true :=
    (exactOn commonModel (by decide +kernel) x).mpr ⟨fun _ => true,by decide +kernel⟩
  rw [same_pair_table] at yes
  have both := (exactOn GuardComponents.Examples.tripleQuery (by decide +kernel) x).mp yes
  have no := (GuardComponents.Examples.triple_projection x).mp both
  simp [x] at no

end CanonicalResidual.PinSummary.ExteriorScope.GuardComparable.Examples
