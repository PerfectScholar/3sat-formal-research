import ResidualAffineDenialOrbitPairProjection
import ResidualAffineDenialOrbitSparseHullControls

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open SparseHull.Controls (bank)

def patterns : List (List Nat × Word) :=
  [([0,1,4],[false,false,false]),
   ([1,2,5],[true,false,true]),
   ([0,3,5],[true,false,false]),
   ([0,2,3],[true,true,true]),
   ([0,1,5],[false,true,false]),
   ([2,3,5],[true,false,true]),
   ([1,2,4],[false,false,true]),
   ([0,2,4],[true,false,false]),
   ([2,3,4],[true,true,true]),
   ([0,3,4],[true,true,true]),
   ([3,4,5],[false,true,false]),
   ([1,2,3],[true,true,true])]

def tables : List Table := patterns.map fun p => bank p.1 p.2

def input : Feedback.Input := (Feedback.bare [],tables)

def raw : CNF Nat := patterns.map fun (ns,word) => List.zipWith (fun v b => (v,!b)) ns word

private theorem tripleRows : raw.all (fun c => c.length == 3) = true := by decide +kernel

theorem raw_width : ∀ c ∈ raw, c.length = 3 :=
  fun c hc => beq_iff_eq.mp (List.all_eq_true.mp tripleRows c hc)

def witness : Assignment := fun v => [1,2,3,5].contains v

theorem comparison_sat : CNF.Satisfiable raw.dropLast := ⟨witness,by decide +kernel⟩

#print axioms raw_width
#print axioms comparison_sat

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.Controls
