
import ResidualAffineDenialOrbitPeriodReclassifyNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient.Reclassify.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query SAT)

set_option maxRecDepth 20000
set_option maxHeartbeats 3300000

def raw (join : Nat) (force : Bool) : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],
    [(0,true),(join,false),(3,true)],[(0,true),(join,false),(3,false)],[(0,force)]]

def fromCNF (f : CNF Nat) : Query := ([],f.map AffineClauseVolume.deny)

def prefixZeros (n : Nat) : Equations :=
  (List.range n).map fun i => ⟨[i+1],false⟩

def gate (i : Nat) : Equations := ⟨[0],false⟩ :: ⟨[i+1],true⟩ :: prefixZeros i

def cascade (n : Nat) : Query :=
  ([],(List.range n).map gate ++ [⟨[0],false⟩ :: prefixZeros n])

def counts (q : Query) (n : Nat) : List Nat :=
  (List.range n).map fun i => (((tick (names q))^[i] (false,q)).2).2.length

theorem raw_width (join : Nat) (force : Bool) : ∀ r ∈ raw join force,r.length ≤ 3 := by simp [raw]

theorem crossing_control :
    counts (fromCNF (raw 4 true)) 4 = [5,3,3,3] := by decide +kernel

theorem matched_shape :
    counts (fromCNF (raw 1 true)) 5 = [5,3,2,1,1] ∧
      counts (fromCNF (raw 1 false)) 5 = [5,3,2,1,1] := by decide +kernel

theorem opposite_answers : SAT (fromCNF (raw 1 true)) ∧ ¬ SAT (fromCNF (raw 1 false)) := by
  have sat : run (fromCNF (raw 1 true)) = some true := by decide +kernel
  have unsat : run (fromCNF (raw 1 false)) = some false := by decide +kernel
  exact ⟨(run_exact sat).mp rfl,fun hit => Bool.false_ne_true ((run_exact unsat).mpr hit)⟩

/-- info: ([7, 6, 5, 4, 3, 2, 1, 1], some true, some true, some false) -/
#guard_msgs in
#eval (counts (cascade 6) 8,run (cascade 6),run (fromCNF (raw 1 true)),run (fromCNF (raw 1 false)))

#print axioms crossing_control
#print axioms matched_shape
#print axioms opposite_answers
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient.Reclassify.Controls
