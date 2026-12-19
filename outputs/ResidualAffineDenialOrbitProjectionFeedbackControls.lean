import ResidualAffineDenialOrbitProjectionFeedback
import ResidualAffineDenialOrbitSparseHullControls

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.FeedbackLoop.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open SparseHull.Controls (bank)

def patterns : List (List Nat × Word) :=
  [([0,3,4],[false,true,false]),
   ([0,3,5],[false,true,false]),
   ([0,3,6],[false,false,true]),
   ([0,4,5],[false,true,true]),
   ([0,4,6],[false,false,false]),
   ([0,5,6],[false,false,false]),
   ([1,3,4],[false,false,true]),
   ([1,3,7],[false,false,false]),
   ([1,3,8],[false,true,true]),
   ([1,4,7],[false,false,true]),
   ([1,4,8],[false,true,false]),
   ([1,7,8],[false,false,false]),
   ([2,5,6],[false,true,true]),
   ([2,5,7],[false,true,true]),
   ([2,5,8],[false,false,true]),
   ([2,6,7],[false,false,false]),
   ([2,6,8],[false,true,false]),
   ([2,7,8],[false,true,false]),
   ([0,1,2],[true,true,true])]

def tables : List Table := patterns.map fun p => bank p.1 p.2

def input : Feedback.Input := (Feedback.bare [],tables)

def raw : CNF Nat := patterns.map fun (ns,word) => List.zipWith (fun v b => (v,!b)) ns word

theorem raw_width : ∀ c ∈ raw, c.length = 3 := by
  have checked : raw.all (fun c => c.length == 3) = true := by decide +kernel
  exact fun c hc => beq_iff_eq.mp (List.all_eq_true.mp checked c hc)

def witness : Assignment := fun v => [0,1,2].contains v

theorem comparison_sat : CNF.Satisfiable raw.dropLast := ⟨witness,by decide +kernel⟩

#print axioms raw_width
#print axioms comparison_sat

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.FeedbackLoop.Controls
