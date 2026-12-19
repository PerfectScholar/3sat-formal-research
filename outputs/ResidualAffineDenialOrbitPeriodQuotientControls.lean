
import ResidualAffineDenialOrbitPeriodQuotientSolve
import ResidualAffineDenialOrbitParityObservationCNF

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient.Controls

open Cslib.Logic.PL
open AffineRows (Equations)
open AffineCoverLeaf (Query)
open ParityObservation (query raw oneParity)

set_option maxHeartbeats 2000000
set_option maxRecDepth 13500

def axes : Equations := (List.range 4).map fun i => ⟨[i],false⟩

def periodic : Table :=
  (axes,[[false,false,false,false],[true,true,false,false],[false,false,false,true],
    [true,true,false,true],[false,false,true,false],[true,true,true,false]])

def aperiodic : Table :=
  (axes,[[false,false,false,false],[true,true,false,false],[false,false,false,true],
    [true,true,false,true],[false,false,true,false],[true,false,false,false]])

def tableStats (t : Table) : Nat × Nat := ((compress t).1.length,(compress t).2.length)

theorem diagonal_control :
    pick periodic = some ([true,true,false,false],0) ∧
      (((compress periodic).1.getD 0 ⟨[],false⟩).vars == [1,0]) = true ∧
      tableStats periodic = (3,3) := by decide +kernel

theorem aperiodic_control : pick aperiodic = none ∧ tableStats aperiodic = (4,6) := by
  decide +kernel

def rawQuery (f : CNF Nat) : Query := ([],f.map AffineClauseVolume.deny)

def problemStats (q : Query) : Nat × Nat × Option Bool × Option Bool :=
  (q.2.length,(reduced q).2.length,terminal (reduced q),run q)

/-- info: [(16, 4, some true, some true), (16, 4, some false, some false), (34, 10, some true, some true),
  (34, 10, some false, some false)] -/
#guard_msgs in
#eval [query 4 (oneParity 4),query 4 (!(oneParity 4)),rawQuery (raw 4 (oneParity 4)),
  rawQuery (raw 4 (!(oneParity 4)))].map problemStats

#print axioms diagonal_control
#print axioms aperiodic_control
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient.Controls
