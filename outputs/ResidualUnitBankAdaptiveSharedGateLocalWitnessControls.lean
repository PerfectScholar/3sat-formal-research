import ResidualUnitBankAdaptiveSharedGateLinearFork

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.LocalWitness.Controls

open Cslib.Logic.PL
open DistinctSupports (support)

def selected : List Nat := [0,9,11]
def left : Clause Nat := [(1,true),(2,true)]
def right : Clause Nat := [(3,false),(4,false)]
def otherLeft : Clause Nat := [(5,true),(6,true)]
def otherRight : Clause Nat := [(7,false),(8,false)]

private def positiveRow : Clause Nat := [(1,true),(0,true),(2,true)]
private def negativeRow : Clause Nat := [(7,false),(8,false),(0,false)]

def core : CNF Nat := [positiveRow,(0,false) :: right,
  (0,true) :: otherLeft,negativeRow,[(9,true),(11,true),(1,true)]]

def outsideContradiction : CNF Nat := [[(10,true)],[(10,false)]]
def withContradiction : CNF Nat := core ++ outsideContradiction

private theorem core_linear : HornPair.LinearThree core := by
  refine ⟨by decide +kernel,?_⟩
  intro r hr q hq different
  have all : core.all (fun a => core.all (fun b =>
      decide (a = b ∨ (support a ∩ support b).card ≤ 1))) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all r hr) q hq)).resolve_left different

private theorem first_fork : Fork core selected 0 left right :=
  fork_of_linear (p := positiveRow) (n := (0,false) :: right)
    core_linear (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (List.Perm.refl _) (by decide +kernel)

private theorem second_fork : Fork core selected 0 otherLeft otherRight :=
  fork_of_linear (p := (0,true) :: otherLeft) (n := negativeRow)
    core_linear (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (List.Perm.refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem contradictory_source : ¬ withContradiction.Satisfiable := by
  rintro ⟨a,works⟩
  have both := (Bool.and_eq_true_iff.mp (by simpa only [withContradiction,CNF.eval_append] using works)).2
  cases bit : a 10 <;> simp [outsideContradiction,CNF.eval_cons,Clause.eval_cons,Literal.eval,bit] at both

theorem first_survives_contradiction : Fork withContradiction selected 0 left right :=
  first_fork.append_of_empty_focus (by decide +kernel)

theorem second_survives_contradiction : Fork withContradiction selected 0 otherLeft otherRight :=
  second_fork.append_of_empty_focus (by decide +kernel)

theorem both_rows_survive :
    (∃ r ∈ SymbolicBlock.compile (withContradiction,selected), r ⊆ left ++ right ∧ left ++ right ⊆ r) ∧
    (∃ r ∈ SymbolicBlock.compile (withContradiction,selected), r ⊆ otherLeft ++ otherRight ∧ otherLeft ++ otherRight ⊆ r) :=
  ⟨hole_forces_row (by decide) first_survives_contradiction.hole,
    hole_forces_row (by decide) second_survives_contradiction.hole⟩

theorem single_gate_rejected : ¬ Packable withContradiction selected := by
  have separate : ∀ l ∈ left ++ right, l ∉ otherLeft ++ otherRight := by decide +kernel
  exact disjoint_holes_refute_pack (by decide) (by decide) (by decide) (fun {_} => separate _)
    first_survives_contradiction.hole second_survives_contradiction.hole

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.LocalWitness.Controls
