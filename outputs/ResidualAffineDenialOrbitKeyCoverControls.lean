import ResidualAffineDenialOrbitKeyCoverSolve

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.KeyCover.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query SAT)

set_option maxRecDepth 21000
set_option maxHeartbeats 4400000

def cell (i : Nat) (x y z : Bool) : Clause Nat :=
  [(0,!x),(1,!y),(i,!z)]

def target (i : Nat) : CNF Nat :=
  [cell i false false false,cell i false true false,cell i true false false]

def anchor (full : Bool) : CNF Nat :=
  [cell 3 false false false,cell 3 false (!full) true,cell 3 true true false]

def raw (full : Bool) : CNF Nat := target 2 ++ target 4 ++ anchor full

def fromCNF (f : CNF Nat) : Query := ([],f.map AffineClauseVolume.deny)

def stats (f : CNF Nat) : Nat × Nat × Nat × Bool × Option Bool :=
  let q := fromCNF f
  (q.2.length,(PeriodQuotient.Reclassify.close q).2.length,(close q).2.length,
    (search (q.1,OrderedOverlap.compileBanks q)).isSome,run q)

theorem check_batch :
    let q := fromCNF (raw true)
    let sizes := (chosen (q.1,OrderedOverlap.compileBanks q)).map fun t => t.2.length
    stats (raw true) = (9,9,5,true,some true) ∧ sizes.count 2 = 2 ∧ sizes.count 3 = 1 := by
  decide +kernel

theorem check_partial : stats (raw false) = (9,9,9,false,none) := by decide +kernel

def collectiveTarget : Equations := [⟨[0],false⟩,⟨[1],false⟩]
def collectiveLeft : Equations := [⟨[0],false⟩,⟨[2],false⟩]
def collectiveRight : Equations := [⟨[1],false⟩,⟨[2],true⟩]

def collective : Query := ([],[collectiveTarget,collectiveLeft,collectiveRight])

theorem collective_fixed :
    (search (collective.1,OrderedOverlap.compileBanks collective)).isSome = false ∧
    (close collective).2.length = 3 := by decide +kernel

theorem collective_covers (a : Assignment) (inTarget : collectiveTarget.Holds a) :
    collectiveLeft.Holds a ∨ collectiveRight.Holds a := by
  have h : a 0 = false ∧ a 1 = false := by
    simpa [collectiveTarget,AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor,
      Bool.zero_eq_false] using inTarget
  cases side : a 2
  · exact Or.inl (by simp [collectiveLeft,AffineSystem.Holds,AffineEquation.Holds,
      Bool.add_eq_xor,Bool.zero_eq_false,side,h.1])
  · exact Or.inr (by simp [collectiveRight,AffineSystem.Holds,AffineEquation.Holds,
      Bool.add_eq_xor,Bool.zero_eq_false,side,h.2])

/-- info: [(9, 9, 5, true, some true), (9, 9, 9, false, none)] -/
#guard_msgs in
#eval [stats (raw true),stats (raw false)]

#print axioms check_batch
#print axioms check_partial
#print axioms collective_fixed
#print axioms collective_covers
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.KeyCover.Controls
