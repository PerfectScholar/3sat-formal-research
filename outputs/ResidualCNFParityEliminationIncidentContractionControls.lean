import ResidualCNFParityEliminationIncidentContractionNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.Incident.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def rails (x y : List Nat) (bit : Bool) : ParityCNF :=
  [[(x,false),(y,!bit)],[(x,true),(y,bit)]]

def near (bit : Bool) : ParityCNF :=
  rails [0,1] [1,2] false ++ rails [0,3] [2,3] bit

def far (bit : Bool) : ParityCNF :=
  rails [0,1] [2,3] false ++ rails [1,2] [0,3] bit

theorem same_edges : supportEdges (near false) = supportEdges (near true) := by decide +kernel

theorem near_single_block (bit : Bool) : Fundamental.Blocks.Wiring.checkOne (near bit) = true := by
  cases bit <;> decide +kernel

theorem near_no_unary_pin (bit : Bool) :
    TwoSAT.solve (toTwoCNF (near bit)) = true ∧ Contraction.discover (near bit) = [] := by
  cases bit <;> decide +kernel

theorem near_recovered_pins (bit : Bool) :
    extraPins (near bit) = [((1,3),false),((1,3),bit)] := by
  cases bit <;> decide +kernel

theorem near_positive_forest :
    ∃ g : ParityCNF, compile (near false) = some g ∧
      (supportEdges g).length = 2 ∧ forestCheck (supportEdges g) = true ∧ solveForest g = some true := by
  refine ⟨(compile (near false)).getD [], ?_⟩
  decide +kernel

theorem near_negative_pin_conflict :
    XORSAT.solve (equations (pins (near true))) = false ∧ compile (near true) = some [[]] := by
  decide +kernel

theorem unary_step_keeps_cycle (bit : Bool) :
    Fundamental.Blocks.Wiring.checkOne ((Contraction.compile (near bit)).getD []) = true := by
  cases bit <;> decide +kernel

theorem near_opposite_verdicts : run 0 (near false) = some true ∧ run 0 (near true) = some false := by
  decide +kernel

theorem far_no_incident_pin (bit : Bool) :
    TwoSAT.solve (toTwoCNF (far bit)) = true ∧ pins (far bit) = [] := by
  cases bit <;> decide +kernel

theorem far_really_forces_disjoint (bit : Bool) :
    forcedRel (toTwoCNF (far bit)) (edgeId (1,2)) (edgeId (3,4)) = some false ∧
      forcedRel (toTwoCNF (far bit)) (edgeId (2,3)) (edgeId (1,4)) = some bit := by
  cases bit <;> decide +kernel

theorem far_keeps_cycle (bit : Bool) :
    (supportEdges ((compile (far bit)).getD [])).length = 4 ∧
      Fundamental.Blocks.Wiring.checkOne ((compile (far bit)).getD []) = true := by
  cases bit <;> decide +kernel

theorem far_positive : ∃ a, parityEval (far false) a = true :=
  ⟨fun _ => false,by decide +kernel⟩

theorem far_negative : ¬ ∃ a, parityEval (far true) a = true := by
  rintro ⟨a,yes⟩
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
    simp [far,rails,parityEval,evalSupport,Bool.add_eq_xor,h0,h1,h2,h3] at yes

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.Incident.Controls
