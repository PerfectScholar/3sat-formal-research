import ResidualGuardedLayerBankBranchPortSolve
import ResidualGuardedLayerBankBranchComponentFamily

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 4800000

def fixture (allows : Bool) : Request :=
  let q := Family.family 3
  ((q.1 ++ [[(0,true),(3,!allows)],[(3,true),(6,false)]],q.2),[0,3,6])

theorem same_supports : (source (fixture false).1).map (List.map Prod.fst) =
    (source (fixture true).1).map (List.map Prod.fst) := rfl

theorem one_component (allows : Bool) : (Components.groups (fixture allows).1).length = 1 := by
  cases allows <;> decide +kernel

theorem interfaces_fit (allows : Bool) : eligible (interfaces (fixture allows)) = true ∧
    (blocks (fixture allows)).length = 3 ∧ ((interfaces (fixture allows)).map (fun q => (table 0 q).length)).sum = 14 := by
  cases allows <;> decide +kernel

theorem previous_declines (allows : Bool) : Components.solve 0 (fixture allows).1 = none := by
  cases allows <;> decide +kernel

theorem compiled_answers (allows : Bool) :
    run 0 (normalize (fixture allows).1,(fixture allows).2) = some allows := by
  cases allows <;> decide +kernel

theorem checked_answers (allows : Bool) : checked 0 (source (fixture allows).1,fixture allows) = some allows := by
  have found := use_bounds (p := fixture allows) (compiled_answers allows)
  simpa only [checked,beq_self_eq_true,ite_true] using found

theorem raw_answers (allows : Bool) : (source (fixture allows).1).Satisfiable ↔ allows = true :=
  (checked_exact (checked_answers allows)).symm

def unknown : Request := (Family.family 1,[])

def refuted : Request :=
  let q := Family.family 1
  (([[(7,true)],[(7,false)]] ++ q.1,q.2),[7])

theorem unknown_bounds : bounds 0 (interfaces unknown) = ([[]],[]) ∧ run 0 unknown = none := by
  decide +kernel

theorem refuted_with_unknown :
    ((interfaces refuted).map (table 0)).any (fun t => t.any (fun r => r.2.isNone)) = true ∧
    run 0 refuted = some false := by
  decide +kernel

def accepted : Request :=
  (([Family.exteriorRow 0],[[[(7,true)],Family.guardTerm 0]]),[7])

theorem accepted_with_unknown :
    ((interfaces accepted).map (table 0)).any (fun t => t.any (fun r => r.2.isNone)) = true ∧
    run 0 accepted = some true := by
  decide +kernel

def wider : Request :=
  let p := fixture true
  (([(0,false),(3,false),(6,false)]::p.1.1,p.1.2),p.2)

theorem wider_declines : eligible (interfaces wider) = false ∧ run 0 wider = none := by decide +kernel

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Controls
