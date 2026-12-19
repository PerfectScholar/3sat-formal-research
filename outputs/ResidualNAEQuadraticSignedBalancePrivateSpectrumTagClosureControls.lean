import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagClosure.Controls

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000

def r : TallyRow := ([(0,5),(1,4),(2,6),(3,5)],[-20,-12,2,10,12])
def q : TallyRow := ([(0,1),(1,1),(2,4),(3,7)],[-3,11])
def t : TallyRow := ([(0,1),(1,2),(2,1),(3,5)],[-9,-7,-3,1,5,7])
def exampleState : TallyState := ([TallyAffine.equation q.1 true],[r,q,t])
def rs := reports 20 exampleState
def st0 := initial 20 exampleState
def st1 := step rs st0
def st2 := step rs st1

theorem first_pass_consistent : XORSAT.solve st0.1=true ∧ XORSAT.solve st1.1=true := by decide +kernel
theorem second_pass_conflict : XORSAT.solve st2.1=false := by decide +kernel
theorem previous_unresolved : JointShadow.solve 20 exampleState=none := by decide +kernel
theorem closure_decides : solve 20 exampleState=some false := by
  have wide : 2 ≤ st0.2.length+1 := by decide +kernel
  let n := st0.2.length+1-2
  have eq : st0.2.length+1=n+2 := by omega
  have ext : st2.1⊆(close 20 exampleState).1 := by
    unfold close
    change st2.1⊆((step rs)^[st0.2.length+1] st0).1
    rw [eq,Function.iterate_add_apply]
    exact iterate_extends rs st2 n
  have dead : XORSAT.solve (close 20 exampleState).1=false := by
    cases h : XORSAT.solve (close 20 exampleState).1 with
    | false => rfl
    | true =>
      obtain ⟨a,fit⟩ := (XORSAT.solve_eq_true_iff _).mp h
      have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,fun e em=>fit e (ext em)⟩
      rw [second_pass_conflict] at yes
      contradiction
  simp [solve,TallyAffine.decideAffine,dead]

#print axioms first_pass_consistent
#print axioms second_pass_conflict
#print axioms previous_unresolved
#print axioms closure_decides

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagClosure.Controls

