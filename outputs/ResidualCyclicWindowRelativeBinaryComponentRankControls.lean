import ResidualCyclicWindowRelativeBinaryComponentRankEntry
import ResidualCyclicWindowRelativeBinaryFrameClosureControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ComponentRank

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open FrameClosure (closedState)
open AffineClauseVolume (Satisfiable)
open AffineFrameConsequences (hull)
open AffineRelativeBasis (solveRank select)
open RelativeBinary (prepare labels)

set_option maxRecDepth 43000
set_option maxHeartbeats 15000000

def pairedParity (offset : Nat) : XORSAT.System :=
  [⟨[offset,offset+1,offset+2],true⟩,⟨[offset+3,offset+4,offset+5],true⟩]

def cross : CNF Nat :=
  ([0,1,2] : List Nat).flatMap fun x => ([3,4,5] : List Nat).map fun y => [(x,false),(y,false)]

def bridge (lastBlocked : Bool) : AffineAbsorption.State :=
  (pairedParity 0 ++ pairedParity 8 ++ [⟨[6],true⟩],
    cross.take 8 ++ (if lastBlocked then cross else cross.take 8).relabel (·+8) ++
      [[(6,false),(7,false)],[(7,false),(0,true)],[(7,false),(8,true)]])

private def relativeSize (s : AffineAbsorption.State) : Nat := (select (hull s.2) (AffineRelativeBasis.project s).1).length

private def liveSizes (parts : List AffineAbsorption.State) : List Nat := (parts.map relativeSize).filter (· != 0)

theorem bridge_satisfiable : Satisfiable (bridge false) := by
  let a (v : Nat) : Bool := ([2,5,6,10,13] : List Nat).contains v
  refine ⟨a,?_,by decide +kernel⟩
  simp [bridge,pairedParity,AffineSystem.Holds,AffineEquation.Holds,a]
  decide +kernel

theorem bridge_unsatisfiable : ¬ Satisfiable (bridge true) := by
  rintro ⟨a,eqs,clauses⟩
  have right : (pairedParity 8).Holds a := fun e he =>
    eqs e (List.mem_append_left _ (List.mem_append_right _ he))
  have mask : (cross.relabel (·+8)).eval a = true := by
    simp only [bridge,ite_true,CNF.eval_append,Bool.and_eq_true] at clauses
    exact clauses.1.2
  rw [CNF.eval_relabel] at mask
  have relocated : (pairedParity 0).Holds (a ∘ (·+8)) := by
    intro r hr
    have moved : (⟨r.vars.map (·+8),r.rhs⟩ : AffineEquation Nat) ∈ pairedParity 8 := by
      simp only [pairedParity,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;> decide
    simpa only [AffineEquation.Holds,List.map_map] using right _ moved
  exact FrameClosure.cross_unsat ⟨a ∘ (·+8),relocated,mask⟩

theorem raw_global_declines : solveRank 2 (bridge false) = none ∧ solveRank 2 (bridge true) = none := by
  constructor <;> decide +kernel

#eval (FrameClosure.solveMixed (pairedParity 0,cross),solveMixed 2 (pairedParity 0,cross),
  FrameClosure.solveMixed (pairedParity 0,cross.take 8),solveMixed 2 (pairedParity 0,cross.take 8))

#eval ([false,true] : List Bool).map fun b =>
  let original := bridge b
  let done := closedState original
  let facts := hull done.2
  let before := PhaseJoin.AffineObservationRank.Components.pieces original
  let after := pieces done facts
  (liveSizes before,relativeSize done,liveSizes after,solveRank 2 done,solveParts 2 done facts)

#print axioms bridge_satisfiable
#print axioms bridge_unsatisfiable
#print axioms raw_global_declines

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ComponentRank
