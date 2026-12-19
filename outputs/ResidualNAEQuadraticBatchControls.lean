import ResidualNAEQuadraticBatchDiscover

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Controls

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery (paired)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def branch (reverse split : Bool) : CNF Nat :=
  [[(0,true),(2,true),(3,true)],[(0,true),(4,true),(5,true)],
    [(1,true),(2,true),(3,true)],[(1,true),(4,true),(if split then 6 else 5,!reverse)]]

def raw (reverse split : Bool) : CNF Nat := paired (branch reverse split)

def instanceFor (reverse split : Bool) : Input :=
  ([0,1],((compile (raw reverse split)).getD (0,[])).2)

def fourTerms (ts : Terms) : Terms := ts.filter (fun t => t.1.length == 4)

private def compared (reverse split : Bool) :=
  let f := raw reverse split
  let terms := polynomial (instanceFor reverse split)
  ((rawStep f 0).isSome,(rawStep f 1).isSome,
    (fourTerms terms).map Prod.snd,fourTerms (aggregate terms),(rawBatch f [0,1]).isSome)

#guard compared false false == (false,false,[8,8],[([2,3,4,5],16)],false)
#guard compared true false == (false,false,[8,-8],[],true)
#guard compared true true == (false,false,[8,-8],[([2,3,4,5],8),([2,3,4,6],-8)],false)
#eval (compared false false,compared true false,compared true true)

private def automatic (reverse split : Bool) : Option Centres := (discover (raw reverse split)).map Prod.fst

#guard (automatic false false,automatic true false,automatic true true) == (none,some [0,1],none)
#eval (automatic false false,automatic true false,automatic true true)

theorem separate_steps_decline :
    rawStep (raw true false) 0 = none ∧ rawStep (raw true false) 1 = none := by
  decide +kernel

theorem cancellation_accepted : (rawBatch (raw true false) [0,1]).isSome = true := by
  decide +kernel

theorem cancellation_discovered : automatic true false = some [0,1] := by
  decide +kernel

theorem different_supports_refuse_pairwise :
    ¬ ∃ ps : RationalTerms, (∀ t ∈ ps, t.1.length ≤ 2) ∧
      ∀ a, rationalValue a ps = value a (polynomial (instanceFor true true)) := by
  have checked : checkedInput (instanceFor true true) = true := by decide +kernel
  apply (batchReduce_refusal checked).mp
  decide +kernel

#print axioms separate_steps_decline
#print axioms cancellation_accepted
#print axioms cancellation_discovered
#print axioms different_supports_refuse_pairwise

end CanonicalResidual.NAE.QuadraticStar.Batch.Controls
