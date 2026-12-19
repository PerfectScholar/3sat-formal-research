import ResidualColourPairRigidSelectorSaturation
import ResidualColourPairRigidSelectorFeedbackNative

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (encSystem)
open Erase (Pattern inspect)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (encOracle conflict_exact)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

def solveWith (c : Context) : Option Bool :=
  if c.1.2.1 then some false else (Contextual.program c).bind solveBoard

def solvePrepared (s : Prepared) : Option Bool := solveWith (s,rigid s)

def attempt (q : Graph × Nat) : Option Bool :=
  let p := inspect q
  if shape p then solvePrepared (prepare p) else none

def answerGraph (g : Graph) : Option Bool := g.1.findSome? fun x => attempt (g,x)

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => Feedback.solveCNF cap f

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

theorem solve_prepared_preserves {s : Prepared} {b : Bool} (before : Feedback.solvePrepared s = some b) :
    solvePrepared s = some b := by
  by_cases bad : s.2.1 = true
  · simpa only [Feedback.solvePrepared,Feedback.solveWith,solvePrepared,solveWith,bad,ite_true] using before
  · cases program : Contextual.program (s,rigid s) with
    | none => simp [Feedback.solvePrepared,Feedback.solveWith,bad,program] at before
    | some qs =>
      have known : Feedback.solveBoard qs = some b := by
        simpa [Feedback.solvePrepared,Feedback.solveWith,bad,program] using before
      simpa [solvePrepared,solveWith,bad,program] using solve_board_preserves known

theorem attempt_exact {g : Graph} {x : Nat} {b : Bool} (live : x ∈ g.1) (got : attempt (g,x) = some b) :
    b = true ↔ Colourable g 3 := by
  change (if shape (inspect (g,x)) then solvePrepared (prepare (inspect (g,x))) else none) = some b at got
  split at got
  · rename_i good
    exact (solve_prepared_exact got).trans (boundary_exact live good).symm
  · contradiction

theorem attempt_preserves {q : Graph × Nat} {b : Bool} (before : Feedback.attempt q = some b) :
    attempt q = some b := by
  by_cases ready : shape (inspect q) = true
  · exact (ite_eq_left ready).trans (solve_prepared_preserves ((ite_eq_left ready).symm.trans before))
  · simp [Feedback.attempt,ready] at before

theorem answer_graph_exact {g : Graph} {b : Bool} (got : answerGraph g = some b) : b = true ↔ Colourable g 3 := by
  obtain ⟨_,live,hit⟩ := List.exists_of_findSome?_eq_some got
  exact attempt_exact live hit

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact Feedback.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : Feedback.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (Feedback.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

private abbrev B := encBool
private abbrev N := encNat
private abbrev V := encNames
private abbrev X := encSystem
private abbrev Js := encChoices
private abbrev S := encState
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev D := encOption B
private abbrev H := encNetwork
private abbrev P := encPair (encPair H (encPair V V)) encOracle
private abbrev K := encPair P V
private abbrev A := encPair H N
private abbrev M := encPair X C
private abbrev T := encPair C M
private abbrev I := encPair B C

set_option maxHeartbeats 1500000

theorem pool_poly : ComputableInPolyTime pool M C := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp (snd X C)
  let catalog := PinSummary.ExteriorScope.GuardPrivate.catalog_poly.comp names
  let test := bool_not.comp (contains (fst M R).snd' (snd M R))
  exact filterWithInput (test := fun (s : Mixed) r => !s.2.contains r) catalog test

theorem plan_poly : ComputableInPolyTime plan M T := pool_poly.prod id'

theorem augment_poly :
    ComputableInPolyTime (fun p : Mixed × CNF Nat => augment p.1 p.2) (encPair M C) M :=
  (fst M C).fst'.prod (listAppend' (fst M C).snd' (snd M C))

theorem readouts_poly :
    ComputableInPolyTime (fun p : Mixed × CNF Nat => readouts p.1 p.2) (encPair M C) C :=
  Feedback.learned_rows_poly.comp (Feedback.Ground.ground_poly.comp augment_poly)

theorem round_poly : ComputableInPolyTime (fun p : Plan × CNF Nat => round p.1 p.2) (encPair T C) C := by
  let W := encPair T C
  let items := readouts_poly.comp ((fst T C).snd'.prod (snd T C))
  let V := encPair W C
  let data := fst V R
  let row := snd V R
  let test := bool_or' (contains data.fst'.snd' row) (contains data.snd' row)
  have keep := filterWithInput (test := fun (p : (Plan × CNF Nat) × CNF Nat) r =>
    p.1.2.contains r || p.2.contains r) (fst W C).fst'.fst' test
  exact (keep.comp (id'.prod items)).of_enc_eq (fun _ => rfl)

theorem tick_poly : ComputableInPolyTime (fun p : Plan × Loop => tick p.1 p.2) (encPair T I) I := by
  let W := encPair T I
  let state := snd T I
  let next := round_poly.comp ((fst T I).prod state.snd')
  let V := encPair W C
  let advance := (bool_not.comp (beq (snd W C) (fst W C).snd'.snd')).prod (snd W C)
  exact (state.fst'.ite (advance.comp ((id' (encIn := W)).prod next)) state).of_enc_eq (fun _ => rfl)

theorem close_poly : ComputableInPolyTime close T C := by
  let pool := fst C M
  let fuel := (length_list R).comp pool
  let size := (PolyBounded.const 3).add pool.polyBounded_length
  let good (p : Plan) (_ : Nat) (st : Loop) := st.2.Sublist p.1
  have init : ∀ p : Plan, good p 0 (true,[]) := fun _ => List.nil_sublist _
  have onward (p : Plan) (i : Nat) (st : Loop) (_ : i < p.1.length)
      (earlier : good p i st) : good p (i+1) (tick p st) := by
    cases flag : st.1
    · simpa [good,tick,flag] using earlier
    · simpa [good,tick,flag] using round_sublist p st.2
  have iter := (iterateWith_spec (step := tick) (id' (encIn := T)) fuel
    (const (encOut := I) (true,[])) tick_poly good init onward size ?_).1
  · exact (snd B C).comp iter
  · intro p _ st _ sub
    have h := length_encList_sublist R sub
    change (C st.2).length ≤ (C p.1).length at h
    change (encPair encBool C st).length ≤ 3 + (C p.1).length
    simp only [length_encPair,encBool_apply,List.length_singleton]
    omega

theorem reduced_poly : ComputableInPolyTime reduced M M :=
  Feedback.Ground.ground_poly.comp (augment_poly.comp ((id' (encIn := M)).prod (close_poly.comp plan_poly)))

theorem mixed_poly : ComputableInPolyTime mixed M D := by
  let width := (computableInPolyTime_all_length_le 2).comp (snd X C)
  exact (width.ite ((Zones.attempt_poly 1 4).comp reduced_poly) (const (encOut := D) none)).of_enc_eq (fun _ => rfl)

theorem primary_poly : ComputableInPolyTime primary S D := mixed_poly.comp Ownership.localize_poly

theorem solve_state_poly : ComputableInPolyTime solveState S D :=
  BinaryTorsoPath.Mixed.orElse_poly Selectors.primary_poly
    (BinaryTorsoPath.Mixed.orElse_poly Feedback.primary_poly
      (BinaryTorsoPath.Mixed.orElse_poly primary_poly
        (BinaryTorsoPath.Mixed.orElse_poly Ownership.primary_poly RowValues.solve_state_poly)))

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
    (Feedback.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation
