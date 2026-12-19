import ResidualWideRelativeContextElimination
import ResidualColourPairRigidSelectorTripleContext

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.WideRelative

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (encSystem)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open Erase (Pattern inspect)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (encOracle conflict_exact)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

namespace WidePorts
export CanonicalResidual.WideRelativeCompletion.Entry
  (attempt attempt_exact attempt_poly)
end WidePorts

namespace PivotPorts
export CanonicalResidual.WideRelativeCompletion.SharedPivot
  (attempt attempt_exact attempt_poly preserves)
end PivotPorts

namespace FactorPorts
export CanonicalResidual.WideRelativeCompletion.Components
  (attempt attempt_exact attempt_poly preserves)
end FactorPorts

namespace CutPorts
export CanonicalResidual.WideRelativeCompletion.Articulation
  (attempt attempt_exact attempt_poly preserves)
end CutPorts

namespace DoubleCutPorts
export CanonicalResidual.WideRelativeCompletion.PairCut
  (attempt attempt_exact attempt_poly preserves)
end DoubleCutPorts

namespace EliminationPorts
export CanonicalResidual.WideRelativeCompletion.ReportElimination
  (attempt attempt_exact attempt_poly preserves)
end EliminationPorts

namespace ContextPorts
export CanonicalResidual.WideRelativeCompletion.ContextElimination
  (attempt attempt_exact attempt_poly preserves)
end ContextPorts

def solveState (s : State) : Option Bool :=
  (ContextPorts.attempt 2 16 (Ownership.localize s)).orElse fun _ => TripleContext.solveState s

theorem solve_state_exact {s : State} {b : Bool} (found : solveState s = some b) :
    b = true ↔ ∃ a,Satisfies s a := by
  cases next : ContextPorts.attempt 2 16 (Ownership.localize s) with
  | none => exact TripleContext.solve_state_exact (by simpa [solveState,next] using found)
  | some v =>
    have hit : ContextPorts.attempt 2 16 (Ownership.localize s) = some b := by
      simpa [solveState,next] using found
    exact (ContextPorts.attempt_exact hit).trans (Ownership.prepare_sat s)

theorem solve_state_preserves {s : State} {b : Bool} (before : TripleContext.solveState s = some b) :
    solveState s = some b := by
  cases next : ContextPorts.attempt 2 16 (Ownership.localize s) with
  | none => simpa [solveState,next] using before
  | some v =>
    have current := (ContextPorts.attempt_exact next).trans (Ownership.prepare_sat s)
    have same : v = b := Bool.eq_iff_iff.mpr (current.trans (TripleContext.solve_state_exact before).symm)
    simp [solveState,next,same]

theorem solve_state_preserves_elimination {s : State} {b : Bool}
    (before : ((EliminationPorts.attempt 2 16 (Ownership.localize s)).orElse
      fun _ => TripleContext.solveState s) = some b) : solveState s = some b := by
  cases direct : EliminationPorts.attempt 2 16 (Ownership.localize s) with
  | none =>
    rw [direct] at before
    exact solve_state_preserves before
  | some r =>
    have retained := ContextPorts.preserves direct
    rw [direct] at before
    unfold solveState
    rw [retained]
    exact before

theorem solve_state_preserves_double_cut {s : State} {b : Bool}
    (before : ((DoubleCutPorts.attempt 2 16 (Ownership.localize s)).orElse
      fun _ => TripleContext.solveState s) = some b) : solveState s = some b := by
  cases direct : DoubleCutPorts.attempt 2 16 (Ownership.localize s) with
  | none =>
    rw [direct] at before
    exact solve_state_preserves before
  | some r =>
    have retained := ContextPorts.preserves (EliminationPorts.preserves direct)
    rw [direct] at before
    unfold solveState
    rw [retained]
    exact before

theorem solve_state_preserves_cut {s : State} {b : Bool}
    (before : ((CutPorts.attempt 2 16 (Ownership.localize s)).orElse
      fun _ => TripleContext.solveState s) = some b) : solveState s = some b := by
  cases direct : CutPorts.attempt 2 16 (Ownership.localize s) with
  | none =>
    rw [direct] at before
    exact solve_state_preserves before
  | some r =>
    have retained := ContextPorts.preserves (EliminationPorts.preserves (DoubleCutPorts.preserves direct))
    rw [direct] at before
    unfold solveState
    rw [retained]
    exact before

theorem solve_state_preserves_factored {s : State} {b : Bool}
    (before : ((FactorPorts.attempt 2 16 (Ownership.localize s)).orElse
      fun _ => TripleContext.solveState s) = some b) : solveState s = some b := by
  cases direct : FactorPorts.attempt 2 16 (Ownership.localize s) with
  | none =>
    rw [direct] at before
    exact solve_state_preserves before
  | some r =>
    have retained := ContextPorts.preserves
      (EliminationPorts.preserves (DoubleCutPorts.preserves (CutPorts.preserves direct)))
    rw [direct] at before
    unfold solveState
    rw [retained]
    exact before

theorem solve_state_preserves_pivoted {s : State} {b : Bool}
    (before : ((PivotPorts.attempt 2 16 (Ownership.localize s)).orElse
      fun _ => TripleContext.solveState s) = some b) : solveState s = some b := by
  cases direct : PivotPorts.attempt 2 16 (Ownership.localize s) with
  | none =>
    rw [direct] at before
    exact solve_state_preserves before
  | some r =>
    have retained := ContextPorts.preserves (EliminationPorts.preserves
      (DoubleCutPorts.preserves (CutPorts.preserves (FactorPorts.preserves direct))))
    rw [direct] at before
    unfold solveState
    rw [retained]
    exact before

theorem solve_state_preserves_unpivoted {s : State} {b : Bool}
    (before : ((WidePorts.attempt 2 16 (Ownership.localize s)).orElse
      fun _ => TripleContext.solveState s) = some b) : solveState s = some b := by
  cases direct : WidePorts.attempt 2 16 (Ownership.localize s) with
  | none =>
    rw [direct] at before
    exact solve_state_preserves before
  | some r =>
    have retained := ContextPorts.preserves (EliminationPorts.preserves
      (DoubleCutPorts.preserves (CutPorts.preserves (FactorPorts.preserves (PivotPorts.preserves direct)))))
    rw [direct] at before
    unfold solveState
    rw [retained]
    exact before

def solveBoard (qs : ChoicesList) : Option Bool := solveState (Contextual.close qs)

theorem solve_board_exact {qs : ChoicesList} {b : Bool} (got : solveBoard qs = some b) :
    b = true ↔ ∃ a,Models qs a :=
  (solve_state_exact got).trans (exists_congr (close_exact qs))

theorem solve_board_preserves {qs : ChoicesList} {b : Bool}
    (before : TripleContext.solveBoard qs = some b) : solveBoard qs = some b :=
  solve_state_preserves before

def solveWith (c : Context) : Option Bool :=
  if c.1.2.1 then some false else (Contextual.program c).bind solveBoard

def solvePrepared (s : Prepared) : Option Bool := solveWith (s,rigid s)

def attempt (q : Graph × Nat) : Option Bool :=
  let p := inspect q
  if shape p then solvePrepared (prepare p) else none

def answerGraph (g : Graph) : Option Bool := g.1.findSome? fun x => attempt (g,x)

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => TripleContext.solveCNF cap f

theorem solve_prepared_exact {p : Pattern} {b : Bool} (got : solvePrepared (prepare p) = some b) :
    b = true ↔ ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d := by
  unfold solvePrepared solveWith at got
  split at got
  · rename_i bad
    obtain rfl := Option.some.inj got
    exact iff_of_false (by decide) (fun ⟨z,_,fit,_⟩ => (conflict_exact (frame_width p)).mp bad ⟨z,fit⟩)
  · rename_i calm
    have sat : (frame p).Satisfiable := by
      by_contra no
      exact calm ((conflict_exact (frame_width p)).mpr no)
    cases h : Contextual.program (prepare p,rigid (prepare p)) with
    | none => simp only [h,Option.bind,reduceCtorEq] at got
    | some qs =>
      have solved : solveBoard qs = some b := by simpa only [h,Option.bind] using got
      exact (solve_board_exact solved).trans ((exists_congr (Contextual.program_exact h)).trans
        ((and_iff_right sat).symm.trans (coherent_board_exact p)))

theorem solve_prepared_preserves {s : Prepared} {b : Bool} (before : TripleContext.solvePrepared s = some b) :
    solvePrepared s = some b := by
  by_cases bad : s.2.1 = true
  · simpa only [TripleContext.solvePrepared,TripleContext.solveWith,solvePrepared,solveWith,bad,ite_true] using before
  · cases program : Contextual.program (s,rigid s) with
    | none => simp [TripleContext.solvePrepared,TripleContext.solveWith,bad,program] at before
    | some qs =>
      have known : TripleContext.solveBoard qs = some b := by
        simpa [TripleContext.solvePrepared,TripleContext.solveWith,bad,program] using before
      simpa [solvePrepared,solveWith,bad,program] using solve_board_preserves known

theorem attempt_exact {g : Graph} {x : Nat} {b : Bool} (live : x ∈ g.1) (got : attempt (g,x) = some b) :
    b = true ↔ Colourable g 3 := by
  change (if shape (inspect (g,x)) then solvePrepared (prepare (inspect (g,x))) else none) = some b at got
  split at got
  · rename_i good
    exact (solve_prepared_exact got).trans (boundary_exact live good).symm
  · contradiction

theorem attempt_preserves {q : Graph × Nat} {b : Bool} (before : TripleContext.attempt q = some b) :
    attempt q = some b := by
  by_cases ready : shape (inspect q) = true
  · exact (ite_eq_left ready).trans (solve_prepared_preserves ((ite_eq_left ready).symm.trans before))
  · simp [TripleContext.attempt,ready] at before

theorem answer_graph_exact {g : Graph} {b : Bool} (got : answerGraph g = some b) : b = true ↔ Colourable g 3 := by
  obtain ⟨_,live,hit⟩ := List.exists_of_findSome?_eq_some got
  exact attempt_exact live hit

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact TripleContext.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : TripleContext.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (TripleContext.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

private abbrev B := encBool
private abbrev N := encNat
private abbrev V := encNames
private abbrev Js := encChoices
private abbrev S := encState
private abbrev C := encCNF
private abbrev D := encOption B
private abbrev H := encNetwork
private abbrev P := encPair (encPair H (encPair V V)) encOracle
private abbrev K := encPair P V
private abbrev A := encPair H N

set_option maxHeartbeats 1500000

theorem solve_state_poly : ComputableInPolyTime solveState S D :=
  BinaryTorsoPath.Mixed.orElse_poly
    ((ContextPorts.attempt_poly 2 16).comp Ownership.localize_poly) TripleContext.solve_state_poly

theorem solve_board_poly : ComputableInPolyTime solveBoard Js D :=
  solve_state_poly.comp Contextual.close_poly

theorem solve_prepared_poly : ComputableInPolyTime solvePrepared P D := by
  let setup := (id' (encIn := P)).prod rigid_poly
  let answer := optionElimWithInput (body := fun (_ : Context) qs => solveBoard qs)
    Contextual.program_poly (const (encOut := D) none) (solve_board_poly.comp (snd K Js))
  let run := (fst P V).snd'.fst'.ite (const (encOut := D) (some false)) answer
  exact (run.comp setup).of_enc_eq (fun s => by
    simp only [solvePrepared,solveWith,Function.comp_apply]
    cases Contextual.program (s,rigid s) <;> rfl)

theorem attempt_poly : ComputableInPolyTime attempt A D :=
  (shape_poly.ite (solve_prepared_poly.comp prepare_poly) (const (encOut := D) none)).comp Erase.inspect_poly

theorem answer_graph_poly : ComputableInPolyTime answerGraph H D :=
  findSome_poly (offer := fun g v => attempt (g,v)) (fst V encEdges) attempt_poly

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (TripleContext.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.WideRelative








