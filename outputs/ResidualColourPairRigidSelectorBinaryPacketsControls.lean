import ResidualColourPairRigidSelectorBinaryPackets
import ResidualAffineParityFixedPointBarrier
import ResidualColourPairRigidSelectorParityFeedbackControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)

namespace Worker
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
  (summarize compile separate solveSmall fitsWord solvePreparedPackets)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Feedback.FixedPoint
  (build build_exact)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair
  (expose)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection
  (interface)
end Worker

private def yesSource : CNF Nat := [[(0,true),(0,true),(0,true)]]
private def noSource : CNF Nat := yesSource ++ [[(0,false),(0,false),(0,false)]]

private def wider : Mixed :=
  ([⟨[0,3],false⟩,⟨[1,4],false⟩,⟨[2,5],false⟩],
    [[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)]])

/-- info: some [[(10, false), (11, true)]] -/
#guard_msgs in
#eval (Worker.summarize ([],[[(0,false),(1,true)]]) (10,11) [⟨[0],false⟩,⟨[1],false⟩]).map Prod.snd

theorem wider_sat : Satisfiable wider := by
  refine ⟨fun _ => true,?_,by decide⟩
  intro e used
  simp only [wider,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> decide

theorem matched_sat : Satisfiable (Worker.build yesSource) := by
  exact (Worker.build_exact (by decide)).mpr ⟨fun _ => true,by decide⟩

theorem matched_unsat : ¬ Satisfiable (Worker.build noSource) := by
  have width : ∀ r ∈ noSource,r.length = 3 := by decide
  rw [Worker.build_exact width]
  rintro ⟨a,model⟩
  cases h : a 0 <;> simp [noSource,yesSource,CNF.eval_cons,Clause.eval_cons,Literal.eval,h] at model

private def measured (f : CNF Nat) : Option (Nat × Nat × Nat) :=
  (Worker.compile (Worker.expose (Worker.build f))).map fun p =>
    let residual := Worker.separate (Worker.expose p)
    (p.1.length,residual.1.length,residual.2.length)

/-- info: (some (21, 1, 22), some (43, 2, 46)) -/
#guard_msgs in
#eval (measured yesSource,measured noSource)

/-- info: 3 -/
#guard_msgs in
#eval (Worker.interface (Worker.expose wider).1 [0,1,2]).length

def readyMixed (s : Mixed) : Bool :=
  match Worker.compile (Worker.expose s) with
  | none => false
  | some p =>
    let t := Worker.separate (Worker.expose p)
    decide ((XORSAT.labels t.1).length ≤ 6) && t.2.all AffineBinaryAbsorption.binary

theorem ready_has_answer {s : Mixed} (ready : readyMixed s = true) :
    ∃ b, CompiledPorts.attempt s = some b := by
  cases compiled : Worker.compile (Worker.expose s) with
  | none => simp [readyMixed,compiled] at ready
  | some packet =>
    let t := Worker.separate (Worker.expose packet)
    have test : (XORSAT.labels t.1).length ≤ 6 ∧ t.2.all AffineBinaryAbsorption.binary = true := by
      simpa only [readyMixed,compiled,Bool.and_eq_true,decide_eq_true_eq] using ready
    let b := (CanonicalResidual.ClosedComponentSqueeze.assignments 6 (XORSAT.labels t.1)).any (Worker.fitsWord t)
    have small : Worker.solveSmall 6 t = some b := by
      simp [Worker.solveSmall,test,b]
    refine ⟨b,?_⟩
    unfold CompiledPorts.attempt
    rw [compiled]
    change Worker.solvePreparedPackets 2 t = some b
    simp [Worker.solvePreparedPackets,small]

theorem matched_answers (yes : readyMixed (Worker.build yesSource) = true)
    (no : readyMixed (Worker.build noSource) = true) :
    CompiledPorts.attempt (Worker.build yesSource) = some true ∧
      CompiledPorts.attempt (Worker.build noSource) = some false := by
  obtain ⟨x,hx⟩ := ready_has_answer yes
  obtain ⟨y,hy⟩ := ready_has_answer no
  have accepts := (CompiledPorts.attempt_exact hx).mpr matched_sat
  have rejects : y = false := Bool.eq_false_iff.mpr (fun h => matched_unsat ((CompiledPorts.attempt_exact hy).mp h))
  exact ⟨accepts ▸ hx,rejects ▸ hy⟩

/-- info: [true, true, true, true, true] -/
#guard_msgs in
#eval [(Iterative.FeedbackPorts.attempt (Worker.build yesSource)).isNone,
  (Iterative.FeedbackPorts.attempt (Worker.build noSource)).isNone,
  readyMixed (Worker.build yesSource),readyMixed (Worker.build noSource),
  (Worker.compile (Worker.expose wider)).isNone]

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves Iterative.Controls.cyclic_entry_regression.1,
    attempt_preserves Iterative.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.Controls
