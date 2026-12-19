import ResidualBinaryOneHotShorteningRun

namespace CanonicalResidual.BinaryOneHotShortening.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 17000
set_option maxHeartbeats 2700000

def bridge : Row := [(0,false),(1,true)]
def variant : Row := [(0,false),(1,false)]
def first : Row := [(0,true),(1,true),(2,true)]
def second : Row := [(3,true),(1,true),(2,true)]
def short : Row := [(1,true),(2,true)]

def cascade : Rows := [bridge,first,second]

theorem a_new_binary_row_unlocks_the_next_pass :
    sweep cascade = [bridge,short,second] ∧
      run cascade = [bridge,short,short] ∧ dispatch (run cascade) = some true := by
  exact ⟨beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel),by decide +kernel⟩

theorem one_sign_controls_the_binary_obstruction :
    run [bridge,first] = [bridge,short] ∧ run [variant,first] = [variant,first] ∧
      ¬ ProjectedBinary [variant] (0,true) (1,true) (2,true) := by
  have stays : run [variant,first] = [variant,first] := beq_iff_eq.mp (by decide +kernel)
  have live : [(0,true),(1,true),(2,true)] ∈ run [variant,first] := by rw [stays]; decide
  have no := fixed_row_obstruction live
  have same : base (run [variant,first]) = [variant] := by
    rw [stays]
    exact beq_iff_eq.mp (by decide +kernel)
  exact ⟨beq_iff_eq.mp (by decide +kernel),stays,same ▸ no⟩

def twins : Rows := [first,[(0,true),(1,true),(2,false)]]

theorem two_wide_rows_can_have_a_joint_binary_identity :
    run twins = twins ∧ ∀ a : Nat → Bool, twins.eval a = CNF.eval a ([[(0,true),(1,true)]] : Rows) := by
  refine ⟨beq_iff_eq.mp (by decide +kernel),fun a => ?_⟩
  cases h : a 0 <;> cases j : a 1 <;> cases k : a 2 <;>
    simp [twins,first,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h,j,k]

#print axioms a_new_binary_row_unlocks_the_next_pass
#print axioms one_sign_controls_the_binary_obstruction
#print axioms two_wide_rows_can_have_a_joint_binary_identity

end CanonicalResidual.BinaryOneHotShortening.Controls
