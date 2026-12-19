import ResidualSeedAutarkyCompactBoundaryTablesParityChain
import ResidualSeedAutarkyCompactBoundaryTablesClosureControls
import ResidualSeedAutarkyCompactBoundaryTablesGaugeControls

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.ParityChain.Controls

open Cslib.Logic.PL
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Satisfiable)
open Tables.Closure.Controls (plane)
open Tables.Gauge.Controls (triples)

set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

def sharedRows : Cslib.Complexity.XORSAT.System :=
  [⟨[0,2,3,4,5,6],false⟩,⟨[1,2,3,4,5,6],true⟩]

theorem suffix_shared_once :
    (CoverEliminate.AffineWires.keys sharedRows).length = 6 ∧
    (CoverEliminate.AffineWires.encode sharedRows).length = 8 := by
  decide +kernel

def pathRows (k : Nat) : CNF Nat :=
  (List.range k).map fun x => [(x,true),(x+1,true),(x+2,true)]

def path (k : Nat) : AffineAbsorption.State :=
  ([⟨List.range (k+2),decide ((k+2)%2 = 1)⟩],pathRows k)

def overlap : AffineAbsorption.State :=
  ([⟨[0,1,2,99],false⟩,⟨[3,4,5,99],false⟩],pathRows 4)

theorem overlap_exposes_a_six_term_row :
    ((projected overlap).1.map fun e => e.vars.length) = [6] := by
  decide +kernel

def dense : AffineAbsorption.State :=
  ([⟨List.range 6,true⟩],triples.flatMap fun (x,y,z) =>
    [[(x,true),(y,true),(z,true)],[(x,false),(y,false),(z,false)]])

theorem dense_satisfiable : Satisfiable dense :=
  ⟨fun x => decide (x < 3),by
    intro e used
    rcases List.mem_singleton.mp used with rfl
    decide +kernel,
    by decide +kernel⟩

def inconsistent : AffineAbsorption.State :=
  ([⟨List.range 6,true⟩],(List.range 6).map (fun x => [(x,true)]))

def shifted (f : CNF Nat) : CNF Nat :=
  f.map (fun r => r.map (fun l => (l.1+20,l.2)))

def rawSource : CNF Nat :=
  plane ++ shifted (((CoverEliminate.AffineWires.encode overlap.1).flatMap
    (fun e => CoverEliminate.Clauses.emit (eqFactor e))) ++ renamed overlap.2)

#print axioms suffix_shared_once
#print axioms overlap_exposes_a_six_term_row
#print axioms dense_satisfiable

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.ParityChain.Controls
