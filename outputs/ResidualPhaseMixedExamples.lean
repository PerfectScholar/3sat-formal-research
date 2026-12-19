import ResidualPhaseMixedWidth

namespace CanonicalResidual.ProjectionWidth.Mixed

open Cslib.Logic.PL

set_option maxRecDepth 32768
set_option maxHeartbeats 2200000

def derived : Unate.Phases :=
  ([[(0,true),(3,true)]], [[(1,false),(2,false)],[(2,true),(3,true)]])

private def rawWitness (v : Nat) : Bool := v == 1 || v == 2

theorem derived_needed :
    (Unate.emit derived).eval rawWitness = true ∧ derived.1.eval rawWitness = false ∧
    derived.2.eval rawWitness = false ∧
    [(1,false),(3,true)] ∉ derived.2 ∧ [(1,false),(3,true)] ∈ (Implicate.pair derived).2 := by
  decide +kernel

theorem derived_at_zero :
    Unate.recognize derived = none ∧ impure (Implicate.pair derived) = [] ∧ recognize 0 derived = some true := by
  have no : Unate.recognize derived = none := by decide +kernel
  have zero : impure (Implicate.pair derived) = [] := by decide +kernel
  exact ⟨no, zero, by decide +kernel⟩

def oneAllowed : Unate.Phases :=
  ([[(0,true),(3,true)],[(0,false),(1,true)]], [[(1,true),(2,true)],[(0,false),(2,true)]])

def oneBlocked : Unate.Phases :=
  ([[(0,true),(2,true)],[(0,false),(3,true)]], [[(0,false),(2,true)],[(1,false),(3,false)]])

private theorem cap_zero_refuses {p : Unate.Phases} (eligible : binary p = true)
    (scope : impure (Implicate.pair p) = [0]) : recognize 0 p = none := by
  rw [recognize, ite_eq_left eligible]
  simp [recognizeBasis, scope]

theorem conflicting_shared_allow :
    impure (Implicate.pair oneAllowed) = [0] ∧ recognize 0 oneAllowed = none ∧ recognize 1 oneAllowed = some true := by
  have scope : impure (Implicate.pair oneAllowed) = [0] := by decide +kernel
  have small := cap_zero_refuses (p := oneAllowed) (by decide +kernel) scope
  exact ⟨scope, small, by decide +kernel⟩

theorem conflicting_shared_block :
    impure (Implicate.pair oneBlocked) = [0] ∧ recognize 0 oneBlocked = none ∧ recognize 1 oneBlocked = some false := by
  have scope : impure (Implicate.pair oneBlocked) = [0] := by decide +kernel
  have small := cap_zero_refuses (p := oneBlocked) (by decide +kernel) scope
  exact ⟨scope, small, by decide +kernel⟩

end CanonicalResidual.ProjectionWidth.Mixed

#print axioms CanonicalResidual.ProjectionWidth.Mixed.derived_needed
#print axioms CanonicalResidual.ProjectionWidth.Mixed.derived_at_zero
#print axioms CanonicalResidual.ProjectionWidth.Mixed.conflicting_shared_allow
#print axioms CanonicalResidual.ProjectionWidth.Mixed.conflicting_shared_block
