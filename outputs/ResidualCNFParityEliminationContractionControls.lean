import ResidualCNFParityEliminationContractionNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 3400000
set_option maxRecDepth 10200

def pairedForce (bit : Bool) : ParityCNF :=
  [[([0,1],bit),([0,2],true)],[([0,1],bit),([0,2],false)]]

def rails (different : Bool) : ParityCNF :=
  [[([0,2],false),([1,2],!different)],[([0,2],true),([1,2],different)]]

def input (bit different : Bool) : ParityCNF := pairedForce bit ++ rails different

def contracted (bit different : Bool) : ParityCNF := (compile (input bit different)).getD []

theorem no_units (b c : Bool) : ∀ r ∈ input b c,r.length = 2 := by
  cases b <;> cases c <;> decide +kernel

theorem original_same_block (b c : Bool) :
    Fundamental.Blocks.Wiring.checkOne (input b c) = true := by
  cases b <;> cases c <;> decide +kernel

theorem same_support :
    supportEdges (input false false) = supportEdges (input true false) := by decide +kernel

theorem forced_single (b c : Bool) : discover (input b c) = [((1,2),b)] := by
  cases b <;> cases c <;> decide +kernel

theorem both_relaxations_live (b c : Bool) :
    TwoSAT.solve (toTwoCNF (input b c)) = true ∧
      XORSAT.solve (equations (discover (input b c))) = true := by
  cases b <;> cases c <;> decide +kernel

theorem same_representatives (different : Bool) :
    (make (input false different)).map (fun p => (p.1,p.2.1)) =
      (make (input true different)).map (fun p => (p.1,p.2.1)) := by
  cases different <;> decide +kernel

theorem removes_cycle (b c : Bool) : (supportEdges (contracted b c)).length = 1 ∧
    forestCheck (supportEdges (contracted b c)) = true := by
  cases b <;> cases c <;> decide +kernel

theorem opposite_outcomes : specialize 0 (input false false) = some true ∧
    specialize 0 (input true false) = some false := by decide +kernel

theorem tilted_positive : specialize 0 (input true true) = some true := by decide +kernel

def clearBias (t : Table) : Table := t.map (fun p => (p.1,p.2.1,false))

theorem clearing_bias_loses_model :
    solveForest (quotient (clearBias (make (input true true))) (input true true)) = some false := by
  decide +kernel

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.Controls
