import ResidualCyclicWindowRelativeBinarySeparatorRankJointSaturation

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.JointSaturation.Control

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineFrameConsequences (hull)

set_option maxRecDepth 44000
set_option maxHeartbeats 9500000

def chain (n : Nat) : State :=
  ((List.range (n-2)).map fun x => ⟨[x,x+1,x+2],false⟩,
    (List.range (n-1)).map fun x => [(x,true),(x+1,true)])

theorem chain_satisfiable (n : Nat) : Satisfiable (chain n) := by
  let a (v : Nat) : Bool := v % 3 != 0
  refine ⟨a,?_,?_⟩
  · intro r used
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
    have partition : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
    have h1 : (v+1) % 3 = ((v % 3)+1) % 3 := by omega
    have h2 : (v+2) % 3 = ((v % 3)+2) % 3 := by omega
    rcases partition with h | h | h <;> simp [AffineEquation.Holds,a,h1,h2,h,Bool.zero_eq_false] <;> decide
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
    have h1 : (v+1) % 3 = ((v % 3)+1) % 3 := by omega
    by_cases h : v % 3 = 0
    · simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,a,h1,h]
    · simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,a,h]

#eval let s := chain 9
  let u := Saturation.run 2 s
  let first := pairPick 2 u u
  let after := step 2 u u
  let nextRegion := PairContraction.selected 2 (after,(3,4))
  let final := run 2 u
  (u.1.length, (Saturation.pick 2 u u).isNone, (first.map Prod.fst),
    (PairContraction.selected 2 (u,(3,4))).isEmpty, nextRegion.map Prod.fst,
    PairContraction.decideResidual 2 s, final.1.length, (next 2 u final).isNone,
    ComponentRank.solveParts 2 final (hull final.2))

#print axioms chain_satisfiable

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.JointSaturation.Control
