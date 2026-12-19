
import ResidualCyclicWindowRelativeBinaryArmTwoEdgeComponents

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 3100000
set_option maxRecDepth 15000

def separated : CNF Nat := [[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)]]
def linked : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,true),(4,true),(5,true)]]
def blocked : CNF Nat := [[(0,true),(1,true),(2,true)],[]]

theorem separated_sat : Satisfiable (TwoEdgePaths.image separated) := by
  apply (TwoEdgePaths.image_exact _).mpr
  change (∀ r ∈ separated,r.length ≤ 3) ∧ ∃ a, separated.eval a = true
  exact ⟨by simp [separated],fun _ => true,by decide⟩

theorem linked_sat : Satisfiable (TwoEdgePaths.image linked) := by
  apply (TwoEdgePaths.image_exact _).mpr
  change (∀ r ∈ linked,r.length ≤ 3) ∧ ∃ a, linked.eval a = true
  exact ⟨by simp [linked],fun _ => true,by decide⟩

theorem blocked_unsat : ¬ Satisfiable (TwoEdgePaths.image blocked) := by
  intro sat
  have source := (TwoEdgePaths.image_exact _).mp sat
  obtain ⟨a,yes⟩ := source.2
  simp [blocked,CNF.eval_cons,Clause.eval_nil] at yes


theorem linked_guards_agree (a : Nat → Bool) (valid : (TwoEdgePaths.image linked).1.Holds a) :
    a (right 0) = a (right 3) := by
  have e0 : falseLink (size 6) (right 0) (some (0,true)) ∈ (TwoEdgePaths.image linked).1 := by decide
  have e3 : falseLink (size 6) (right 3) (some (0,true)) ∈ (TwoEdgePaths.image linked).1 := by decide
  exact ((falseLink_exact ..).mp (valid _ e0)).trans ((falseLink_exact ..).mp (valid _ e3)).symm

theorem separated_guards_can_differ :
    ∃ a, (TwoEdgePaths.image separated).1.Holds a ∧ (TwoEdgePaths.image separated).2.eval a = true ∧
      a (right 0) ≠ a (right 3) := by
  let source (v : Nat) : Bool := v != 3
  have inputSat : separated.eval source = true := by decide
  have width : ∀ r ∈ separated,r.length ≤ 3 := by simp [separated]
  obtain ⟨a,decode,holds,valid⟩ := (encode_projection width source).mpr inputSat
  have cast : TwoEdgePaths.image separated = encode separated := by decide
  have given : (TwoEdgePaths.image separated).1.Holds a := cast.symm ▸ holds
  have e0 : falseLink (size 6) (right 0) (some (0,true)) ∈ (TwoEdgePaths.image separated).1 := by decide
  have e3 : falseLink (size 6) (right 3) (some (3,true)) ∈ (TwoEdgePaths.image separated).1 := by decide
  have read : a ∘ sourceName (size 6) = source := decode
  have v0 := (falseLink_exact _ _ _ a).mp (given _ e0)
  have v3 := (falseLink_exact _ _ _ a).mp (given _ e3)
  rw [read] at v0 v3
  refine ⟨a,given,cast.symm ▸ valid,?_⟩
  rw [v0,v3]
  decide

def view (f : CNF Nat) (phase : Bool) : State :=
  let s := TwoEdgePaths.image f
  reduced (Boundary.header s) phase s.1

def bankCounts (f : CNF Nat) : Nat × List Nat :=
  let q := view f false
  (bankSize (XORSAT.labels q.1).length,
    ((Pieces q).map fun p => bankSize (XORSAT.labels p.1).length))

#print axioms separated_sat
#print axioms linked_sat
#print axioms blocked_unsat
#print axioms linked_guards_agree
#print axioms separated_guards_can_differ

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Controls
