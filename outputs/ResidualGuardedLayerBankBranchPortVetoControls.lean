import ResidualGuardedLayerBankBranchPortVetoBatch

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxHeartbeats 4200000

def tailRow (v : Nat) : Clause Nat := [(0,true),(1,true),(v,true)]
def frame (flip : Bool) : CNF Nat := [[(2,false),(3,flip)]]
def wide : CNF Nat := [tailRow 2,tailRow 3]
def fixture (flip : Bool) : CNF Nat := frame flip ++ wide

theorem same_supports : (fixture false).map (List.map Prod.fst) = (fixture true).map (List.map Prod.fst) := rfl

theorem single_declines (flip : Bool) :
    LocalBinary.tryRow (frame flip) (tailRow 2) = none ∧ LocalBinary.tryRow (frame flip) (tailRow 3) = none := by
  cases flip <;> decide +kernel

theorem pair_gate (flip : Bool) : ripe (inspect (build (frame flip)) (tailRow 2,tailRow 3)) = !flip := by
  cases flip <;> decide +kernel

theorem shared_clause (a : Assignment) :
    accepts (frame false) (tailRow 2,tailRow 3) a ↔
      (frame false).eval a = true ∧ Clause.eval a [(0,true),(1,true)] = true := by
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
    simp [accepts,frame,tailRow,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h0,h1,h2,h3]

theorem run_pair (flip : Bool) : run (fixture flip) = if flip then none else some true := by
  cases flip <;> decide +kernel

def exposed (flip : Bool) : CNF Nat := [[(0,false)],[(1,false)]] ++ fixture flip

theorem exposed_answers (flip : Bool) : run (exposed flip) = some flip := by
  cases flip <;> decide +kernel

def overlap : State :=
  ([[(2,false),(3,false)],[(3,false),(4,false)]],[tailRow 2,tailRow 3,tailRow 4])

theorem overlapping_batch :
    ripe (inspect (build overlap.1) (tailRow 2,tailRow 3)) = true ∧
    ripe (inspect (build overlap.1) (tailRow 3,tailRow 4)) = true ∧
    ripe (inspect (build overlap.1) (tailRow 2,tailRow 4)) = false ∧
    (batch overlap).2 = [] := by decide +kernel

def knownTables : List Table := wide.map (fun r => table3 (factor r))

theorem actual_tables (flip : Bool) :
    combine (frame flip,knownTables) = if flip then none else some true := by
  have reconstructed : vetoRows knownTables = wide := by decide +kernel
  change run (frame flip ++ vetoRows knownTables) = _
  rw [reconstructed]
  exact run_pair flip

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Controls
