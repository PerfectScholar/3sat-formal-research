import ResidualAffineDenialOrbitTwoKernelsNative
import ResidualAffineDenialOrbitTwoKernelRecognition

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.TwoKernels.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineCoverLeaf (Query SAT)

set_option maxRecDepth 19000
set_option maxHeartbeats 4100000

def leftCell (a b : Bool) : Equations := [⟨[0],a⟩,⟨[1],b⟩]
def rightCell (a b : Bool) : Equations := [⟨[0,2],a⟩,⟨[1,2],b⟩]

def crossed (missing : Bool) : Query :=
  ([],[leftCell false false,leftCell false true,leftCell true false,
    rightCell false missing,rightCell true !missing])

def third : Query := ([],(crossed true).2 ++ [[⟨[2],false⟩]])

def wide (n : Nat) : Query :=
  let left (b : Bool) : Equations := (List.range n).map fun v => ⟨[v],b⟩
  let right (b : Bool) : Equations := (List.range n).map fun v => ⟨[v+1],b⟩
  ([],[left false,left true,right false,right true])

def statistics (q : Query) : Option (Nat × Nat × Nat × Nat) :=
  (compileBanks q).map fun (a,b) =>
    let t := marked (q.1,(a,b))
    (a.1.length,b.1.length,(free q.1 a.1 b.1).length,joined t.1 t.2)

theorem crossed_answers : SAT (crossed true) ∧ ¬ SAT (crossed false) := by
  have yes : run (crossed true) = some true := by decide +kernel
  have no : run (crossed false) = some false := by decide +kernel
  exact ⟨(run_exact yes).mp rfl,fun sat => Bool.false_ne_true ((run_exact no).mpr sat)⟩

/-- info: ((none, some (2, 2, 1, 4), some true), none, some (2, 2, 1, 2), some false) -/
#guard_msgs in
#eval ((Cells.run (crossed true),statistics (crossed true),run (crossed true)),
  Cells.run (crossed false),statistics (crossed false),run (crossed false))

/-- info: ((some (16, 16, 1, 2), some true), none, none) -/
#guard_msgs in
#eval ((statistics (wide 16),run (wide 16)),statistics third,run third)

#print axioms crossed_answers

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.TwoKernels.Controls
