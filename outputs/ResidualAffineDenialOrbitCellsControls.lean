import ResidualAffineDenialOrbitCellsNative
import ResidualAffineDenialOrbitAlignedControls

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineCoverLeaf (Query)
open Aligned.Controls (caseBoard sample base point)

set_option maxRecDepth 17000
set_option maxHeartbeats 3200000

def pins : List (Nat × Bool) := (List.range 4).map (·,true)

def collisionSample : Query :=
  (base,caseBoard true false false :: (sample true).2.take 3)

def normal (x y : Bool) : Equations := [⟨[0],x⟩,⟨[1],y⟩]
def alternate (x y : Bool) : Equations := [⟨[0,1],x+y⟩,⟨[1],y⟩]

def holes : Query :=
  ([],[normal false true,alternate false true,normal true false,
    alternate true false,normal true true,alternate true true])

def full : Query :=
  ([],[normal false false,alternate false false,(normal false false).reverse,
    normal false true,normal true false,normal true true])

def nonparallel : Query := ([],[[⟨[0],false⟩],normal true true])

def sparse (n : Nat) : Query :=
  let lo : Equations := (List.range n).map fun v => ⟨[v],false⟩
  let hi : Equations := (List.range n).map fun v => ⟨[v],true⟩
  ([],[lo,hi,lo.reverse])

def size (q : Query) : Option (Nat × Nat) :=
  (compile q).map fun t => (t.1.length,t.2.length)

theorem control_answers : AffineCoverLeaf.SAT holes ∧ ¬ AffineCoverLeaf.SAT full := by
  constructor
  · refine ⟨fun _ => false,by simp [holes,AffineSystem.Holds],?_⟩
    intro d hd
    change d ∈ holes.2 at hd
    simp only [holes,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [normal,alternate,AffineSystem.Holds,AffineEquation.Holds]
    decide
  · rintro ⟨a,_,rest⟩
    have d (x y : Bool) : normal x y ∈ full.2 := by cases x <;> cases y <;> decide
    exact rest (normal (a 0) (a 1)) (d ..) (by simp [normal,AffineSystem.Holds,AffineEquation.Holds])

def moments (q : Query) : Nat × Nat × Nat :=
  (AffineCoverMultiplicity.scale q,AffineCoverMultiplicity.single q,AffineCoverMultiplicity.double q)

#guard moments holes == moments full

/-- info: ((some (2, 3), none, some true), some (2, 4), none, some false) -/
#guard_msgs in
#eval ((size holes,AffineCoverMultiplicity.run holes,run holes),size full,AffineCoverMultiplicity.run full,run full)

/-- info: ((some (3, 4), some true, some true), some (3, 4), some false, some true) -/
#guard_msgs in
#eval ((size (sample true),orbitCheck (sample true,pins),run (sample true)),
  size collisionSample,orbitCheck (collisionSample,pins),run collisionSample)

/-- info: ((some (20, 2), none, some true), none, none) -/
#guard_msgs in
#eval ((size (sparse 20),AffineCoverPhaseBudget.run (sparse 20),run (sparse 20)),
  size nonparallel,run nonparallel)

def choices (q : Query) : Option (Bool × Bool × Bool) :=
  (compile q).map fun t =>
    (chooseSide t (point false false false),chooseSide t (point false true true),
      chooseSide t (point true true true))

/-- info: some (true, false, true) -/
#guard_msgs in
#eval choices (sample true)

#print axioms control_answers

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.Controls
