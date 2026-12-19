import ResidualAffineLocalBinaryInterfaceNative
import ResidualColourPairRigidSelectorSharedScaffoldNative

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (encSystem)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open Erase (Pattern inspect)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (encOracle conflict_exact)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

namespace Direct
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (attempt attempt_exact attempt_poly)
end Direct

def fromReduced (s : Mixed) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then Direct.attempt 1 4 (SharedScaffold.reduced s) else none

theorem from_reduced_exact {s : Mixed} {b : Bool} (found : fromReduced s = some b) :
    b = true ↔ Satisfiable s := by
  unfold fromReduced at found
  split at found
  · rename_i width
    have thin : Binary s.2 := fun r used => decide_eq_true_eq.mp (List.all_eq_true.mp width r used)
    have previous : SharedScaffold.reduced s = Saturation.reduced s := by
      simp only [SharedScaffold.reduced,Saturation.reduced,SharedScaffold.close_eq thin]
    rw [previous] at found
    exact (Direct.attempt_exact found).trans (exists_congr (Saturation.reduced_exact thin))
  · contradiction

def wider (s : Mixed) : Option Bool :=
  (Direct.attempt 1 4 s).orElse fun _ => fromReduced s

theorem wider_exact {s : Mixed} {b : Bool} (found : wider s = some b) :
    b = true ↔ Satisfiable s := by
  cases first : Direct.attempt 1 4 s with
  | none => exact from_reduced_exact (by simpa [wider,first] using found)
  | some result =>
    exact Direct.attempt_exact (by simpa [wider,first] using found : Direct.attempt 1 4 s = some b)

def solveState (s : State) : Option Bool :=
  (Selectors.primary s).orElse fun _ =>
    (wider (Ownership.localize s)).orElse fun _ => SharedScaffold.solveState s

theorem solve_state_exact {s : State} {b : Bool} (found : solveState s = some b) :
    b = true ↔ ∃ a,Satisfies s a := by
  cases cheap : Selectors.primary s with
  | some v =>
    exact Selectors.primary_exact (by simpa [solveState,cheap] using found : Selectors.primary s = some b)
  | none =>
    cases wide : wider (Ownership.localize s) with
    | some v =>
      exact (wider_exact
        (by simpa [solveState,cheap,wide] using found : wider (Ownership.localize s) = some b)).trans
        (Ownership.prepare_sat s)
    | none =>
      exact Saturation.solve_state_exact
        (by simpa [solveState,cheap,wide,SharedScaffold.solve_state_eq] using found)

theorem solve_state_preserves {s : State} {b : Bool} (before : SharedScaffold.solveState s = some b) :
    solveState s = some b := by
  cases cheap : Selectors.primary s with
  | some v =>
    simpa [solveState,SharedScaffold.solveState,cheap] using before
  | none =>
    cases wide : wider (Ownership.localize s) with
    | none => simpa [solveState,cheap,wide] using before
    | some v =>
      have picked := (wider_exact wide).trans (Ownership.prepare_sat s)
      have earlier := Saturation.solve_state_exact ((SharedScaffold.solve_state_eq s).symm.trans before)
      have same : v = b := Bool.eq_iff_iff.mpr (picked.trans earlier.symm)
      simp [solveState,cheap,wide,same]

def solveBoard (qs : ChoicesList) : Option Bool := solveState (Contextual.close qs)

theorem solve_board_exact {qs : ChoicesList} {b : Bool} (got : solveBoard qs = some b) :
    b = true ↔ ∃ a,Models qs a :=
  (solve_state_exact got).trans (exists_congr (close_exact qs))

theorem solve_board_preserves {qs : ChoicesList} {b : Bool}
    (before : SharedScaffold.solveBoard qs = some b) : solveBoard qs = some b :=
  solve_state_preserves before

def solveWith (c : Context) : Option Bool :=
  if c.1.2.1 then some false else (Contextual.program c).bind solveBoard

def solvePrepared (s : Prepared) : Option Bool := solveWith (s,rigid s)

def attempt (q : Graph × Nat) : Option Bool :=
  let p := inspect q
  if shape p then solvePrepared (prepare p) else none

def answerGraph (g : Graph) : Option Bool := g.1.findSome? fun x => attempt (g,x)

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => SharedScaffold.solveCNF cap f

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

theorem solve_prepared_preserves {s : Prepared} {b : Bool} (before : SharedScaffold.solvePrepared s = some b) :
    solvePrepared s = some b := by
  by_cases bad : s.2.1 = true
  · simpa only [SharedScaffold.solvePrepared,SharedScaffold.solveWith,solvePrepared,solveWith,bad,ite_true] using before
  · cases program : Contextual.program (s,rigid s) with
    | none => simp [SharedScaffold.solvePrepared,SharedScaffold.solveWith,bad,program] at before
    | some qs =>
      have known : SharedScaffold.solveBoard qs = some b := by
        simpa [SharedScaffold.solvePrepared,SharedScaffold.solveWith,bad,program] using before
      simpa [solvePrepared,solveWith,bad,program] using solve_board_preserves known

theorem attempt_exact {g : Graph} {x : Nat} {b : Bool} (live : x ∈ g.1) (got : attempt (g,x) = some b) :
    b = true ↔ Colourable g 3 := by
  change (if shape (inspect (g,x)) then solvePrepared (prepare (inspect (g,x))) else none) = some b at got
  split at got
  · rename_i good
    exact (solve_prepared_exact got).trans (boundary_exact live good).symm
  · contradiction

theorem attempt_preserves {q : Graph × Nat} {b : Bool} (before : SharedScaffold.attempt q = some b) :
    attempt q = some b := by
  by_cases ready : shape (inspect q) = true
  · exact (ite_eq_left ready).trans (solve_prepared_preserves ((ite_eq_left ready).symm.trans before))
  · simp [SharedScaffold.attempt,ready] at before

theorem answer_graph_exact {g : Graph} {b : Bool} (got : answerGraph g = some b) : b = true ↔ Colourable g 3 := by
  obtain ⟨_,live,hit⟩ := List.exists_of_findSome?_eq_some got
  exact attempt_exact live hit

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact SharedScaffold.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : SharedScaffold.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (SharedScaffold.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

private abbrev B := encBool
private abbrev N := encNat
private abbrev V := encNames
private abbrev X := encSystem
private abbrev Js := encChoices
private abbrev S := encState
private abbrev C := encCNF
private abbrev D := encOption B
private abbrev H := encNetwork
private abbrev P := encPair (encPair H (encPair V V)) encOracle
private abbrev K := encPair P V
private abbrev A := encPair H N
private abbrev M := encPair X C

set_option maxHeartbeats 1500000

theorem from_reduced_poly : ComputableInPolyTime fromReduced M D := by
  let width := (computableInPolyTime_all_length_le 2).comp (snd X C)
  exact (width.ite ((Direct.attempt_poly 1 4).comp SharedScaffold.reduced_poly)
    (const (encOut := D) none)).of_enc_eq (fun _ => rfl)

theorem wider_poly : ComputableInPolyTime wider M D :=
  BinaryTorsoPath.Mixed.orElse_poly (Direct.attempt_poly 1 4) from_reduced_poly

theorem solve_state_poly : ComputableInPolyTime solveState S D :=
  BinaryTorsoPath.Mixed.orElse_poly Selectors.primary_poly
    (BinaryTorsoPath.Mixed.orElse_poly (wider_poly.comp Ownership.localize_poly) SharedScaffold.solve_state_poly)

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
    (SharedScaffold.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface

