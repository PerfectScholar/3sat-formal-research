import ResidualImplicationSyndromeGroundedScaffold
import ResidualImplicationSyndromeHistoryScaffoldReplay
import ResidualBinaryComponentInterfaceObstruction

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Grounded.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 16000
set_option maxHeartbeats 4200000

def parity : Query := ([⟨[0,1,2],false⟩],[[(0,false)]])

def outside : CNF Nat := [[(1,true),(9,true)],[(2,true),(10,true)]]

def correlated : Query := (parity.1,parity.2 ++ outside)

def deadOutside : CNF Nat := outside ++ [[(9,false)],[(2,false),(10,false)],[(10,true)]]

def conflict : Query := (parity.1,parity.2 ++ deadOutside)

def raw (q : Query) : CNF Nat := AffineCertificate.rows (0,1,2,false) ++ q.2

def three : Query := ([⟨[1,2,3],false⟩],
  [[(1,true),(9,true)],[(2,true),(10,true)],[(3,true),(11,true)]])

def paired : Query := (three.1,three.2 ++
  [[(1,false),(12,true)],[(1,true),(12,false)],[(2,false),(12,true)],[(2,true),(12,false)]])

def allPhases (q : Query) :=
  ProjectedPins.Shared.run (GuardImplicationTable.build (Sites.layout q).2,8) [1,2,3]

open BinaryComponentInterface (majority)

private def zero : Nat → Bool := fun v => Nat.ble 4 v
private def first : Nat → Bool := fun v => (v == 1) || (v == 2) || zero v
private def second : Nat → Bool := fun v => (v == 1) || (v == 3) || zero v

theorem three_not_binary_projection :
    ¬ ∃ f : CNF Nat, ProjectedPins.Binary f ∧
      ∀ a, three.2.eval a = true →
        ((∃ w, f.eval (blend [1,2,3] a w) = true) ↔ Sites.Extends three [1,2,3] a) := by
  rintro ⟨f,thin,describes⟩
  let row : AffineEquation Nat := ⟨[1,2,3],false⟩
  let votes := majority zero first second
  have extension {a : Nat → Bool} (h : row.Holds a) (b : three.2.eval a = true) :
      Sites.Extends three [1,2,3] a := by
    refine ⟨a,?_,b,fun _ _ => rfl⟩
    intro e inSystem
    have same : e = row := by simpa [three,row] using inSystem
    subst e
    exact h
  have lifted {a : Nat → Bool} (h : row.Holds a) (b : three.2.eval a = true) :
      ∃ w, f.eval (blend [1,2,3] a w) = true := (describes a b).mpr (extension h b)
  have hz : ∃ w, f.eval (blend [1,2,3] zero w) = true := lifted (by decide +kernel) (by decide +kernel)
  have hf : ∃ w, f.eval (blend [1,2,3] first w) = true := lifted (by decide +kernel) (by decide +kernel)
  have hs : ∃ w, f.eval (blend [1,2,3] second w) = true := lifted (by decide +kernel) (by decide +kernel)
  have yes : ∃ w, f.eval (blend [1,2,3] votes w) = true :=
    BinaryComponentInterface.projected_majority
      (rel := fun a => ∃ w, f.eval (blend [1,2,3] a w) = true)
      thin (fun _ => Iff.rfl) hz hf hs
  obtain ⟨w,holds,_,agrees⟩ := (describes votes (by decide +kernel)).mp yes
  have h := holds row (by simp [three,row])
  have v₁ := agrees 1 (by simp)
  have v₂ := agrees 2 (by simp)
  have v₃ := agrees 3 (by simp)
  have impossible : ¬ row.Holds votes := by decide +kernel
  apply impossible
  simpa only [row,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,v₁,v₂,v₃]
    using h

def verify : IO Unit := do
  let wider := Scaffold.Replay.wider
  let old := (Scaffold.Replay.Prior.attempt 0 4 wider, Scaffold.attempt 0 wider)
  let widerDecision := attempt 0 4 wider
  let rawWider := Scaffold.Replay.raw wider
  let sizes := ((extract rawWider).1.length,(prepareCNF rawWider).1.length)
  let flat := decideCNF 0 4 rawWider
  if old != (none,none) || widerDecision != some true || sizes != (8,2) || flat != some true then
    throw (IO.userError s!"Two-port control: {repr (old,widerDecision,sizes,flat)}")
  IO.println s!"Two-port control (prior, grounded, affine row counts, flat): {repr (old,widerDecision,sizes,flat)}"
  let some formula := compile 0 4 correlated
    | throw (IO.userError "Missing two-port relation")
  let assignments := [zero,first,second,majority zero first second]
  let agreement := assignments.map formula.eval
  let equalDecision := decideCNF 0 4 (raw correlated)
  let conflictPhases := ProjectedPins.Shared.run (GuardImplicationTable.build deadOutside,1) [1,2]
  let conflictDecision := attempt 0 4 conflict
  let rawConflict := decideCNF 0 4 (raw conflict)
  if agreement != [true,true,false,false] || equalDecision != some true ||
      (Sites.layout conflict).2 != deadOutside || !TwoSAT.solve deadOutside ||
      conflictPhases != some [[(1,true),(2,false)]] ||
      conflictDecision != some false || rawConflict != some false then
    throw (IO.userError s!"Equality and conflict: {repr (formula,agreement,equalDecision,conflictPhases,conflictDecision,rawConflict)}")
  IO.println s!"Equality and conflict: {repr (formula,agreement,equalDecision,conflictPhases,conflictDecision,rawConflict)}"
  let free := allPhases three
  let coupled := allPhases paired
  let answers := replies 0 three (free.getD [])
  let freeDecision := attempt 0 8 three
  let coupledDecision := attempt 0 4 paired
  let rawCoupled := decideCNF 0 4 (AffineCertificate.rows (1,2,3,false) ++ paired.2)
  if free.map List.length != some 8 || coupled.map List.length != some 4 ||
      !answers.all (fun r => r.2.isSome) || freeDecision.isSome ||
      coupledDecision != some true || rawCoupled != some true then
    throw (IO.userError s!"Three-port controls: {repr (free.map List.length,answers,freeDecision,coupled.map List.length,coupledDecision,rawCoupled)}")
  IO.println s!"Three-port controls: {repr (free.map List.length,answers,freeDecision,coupled.map List.length,coupledDecision,rawCoupled)}"

#eval verify

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Grounded.Replay
