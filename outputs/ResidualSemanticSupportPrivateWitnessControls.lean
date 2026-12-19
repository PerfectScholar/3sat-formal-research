import ResidualSemanticSupportPrivateWitnessNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def star (last : Bool) : CNF Nat :=
  [[(5,false),(11,true)],[(9,true),(11,true)],[(20,false),(11,last)]]

def border : List Nat := [5,9,20]

def rename (v : Nat) : Nat := 97*v+3

def scrambled : CNF Nat := ((star true).relabel rename).reverse.map List.reverse

theorem need_three_contacts :
    layout 1 (star true) [5,9] [11] = false ∧ offer 1 (star true) border 11 = [11] := by
  decide +kernel

theorem sign_changes_private_pay :
    layout 1 (star false) border [11] = true ∧ offer 1 (star false) border 11 = [] := by
  decide +kernel

theorem renamed_and_reordered :
    offer 1 scrambled (border.map rename) (rename 11) = [rename 11] := by decide +kernel

def tied : CNF Nat := [[(5,false),(11,true)],[(5,true),(11,false)]]

theorem neutral_can_require_the_contact : NeutralFlood.Neutral tied [11] ∧
    passes 1 tied [5] [11] = false := by
  refine ⟨?_,by decide +kernel⟩
  intro a
  let w (v : Nat) := if v = 11 then a 5 else a v
  refine ⟨w,?_,?_⟩
  · intro v off
    have different : v ≠ 11 := by simpa using off
    simp [w,different]
  have all : TwoTerminal.localRows tied [11] = tied := by decide +kernel
  rw [all]
  cases h : a 5 <;> simp [tied,CNF.eval_cons,Clause.eval_cons,Literal.eval,w,h]

theorem actual_entry :
    attempt 3 1 scrambled = some true ∧ attempt 3 1 [[(4,true)],[(4,false)]] = some false := by
  decide +kernel

end CanonicalResidual.SemanticSupport.PrivateWitness.Controls
