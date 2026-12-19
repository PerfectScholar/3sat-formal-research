import ResidualCNFParityEliminationConditionalHullNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.AffineFrameConsequences (hull)

set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ pairs xs

def fourEdges : List (List Nat) := [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]

def four (bit : Bool) : ParityCNF :=
  (pairs fourEdges).map fun (x,y) => [(x,bit),(y,bit)]

def earlier (f : ParityCNF) : Option Bool :=
  let s := Fundamental.prepare f
  AffineRelativeBasis.solveGiven 0 s (hull s.2)

theorem four_same_support : supportEdges (four false) = supportEdges (four true) := by decide +kernel

theorem four_prior_open (bit : Bool) : earlier (four bit) = none := by
  cases bit <;> decide +kernel

theorem four_feedback_result :
    specialize 0 (four false) = some true ∧ specialize 0 (four true) = some false := by
  decide +kernel

theorem four_feedback_forces_target (bit : Bool) :
    let s := Fundamental.prepare (four bit)
    let fresh := learn s
    fresh = s.2.distinctVars.map (fun v => [(v,bit)]) := by
  cases bit <;> decide +kernel

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Controls
