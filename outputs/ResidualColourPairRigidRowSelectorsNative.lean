import ResidualColourPairRigidRowSelectors
import ResidualColourPairRigidRowValuesNative

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (Eqn Equations encEqn encSystem)
open Erase (Pattern inspect)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (encOracle conflict_exact)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

theorem primary_total_of_relative_rank (s : State)
    (fits : AffineFrameRankOne.RelativeRankAtMostOne
      (AffineFrameConsequences.hull (compile s).2,(AffineAbsorption.project (compile s,[])).1)) :
    (primary s).isSome = true := by
  have width : ∀ r ∈ (compile s).2,r.length ≤ 2 := clauses_width _ _
  have ready := (AffineFrameRankOne.rankSolve_recognizes (compile s) width).mpr fits
  cases old : Contextual.decideState s <;>
    cases narrow : AffineBinaryAbsorption.solveBinary (compile s) <;>
    simp [primary,AffineFrameRankOne.solveState,old,narrow,ready]

def solveWith (c : Context) : Option Bool :=
  if c.1.2.1 then some false else (Contextual.program c).bind solveBoard

def solvePrepared (s : Prepared) : Option Bool := solveWith (s,rigid s)

def attempt (q : Graph × Nat) : Option Bool :=
  let p := inspect q
  if shape p then solvePrepared (prepare p) else none

def answerGraph (g : Graph) : Option Bool := g.1.findSome? fun x => attempt (g,x)

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => RowValues.solveCNF cap f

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

theorem solve_prepared_preserves {s : Prepared} {b : Bool} (before : RowValues.solvePrepared s = some b) :
    solvePrepared s = some b := by
  by_cases bad : s.2.1 = true
  · simpa only [RowValues.solvePrepared,RowValues.solveWith,solvePrepared,solveWith,bad,ite_true] using before
  · cases program : Contextual.program (s,rigid s) with
    | none => simp [RowValues.solvePrepared,RowValues.solveWith,bad,program] at before
    | some qs =>
      have known : RowValues.solveBoard qs = some b := by
        simpa [RowValues.solvePrepared,RowValues.solveWith,bad,program] using before
      simpa [solvePrepared,solveWith,bad,program] using solve_board_preserves known

theorem attempt_exact {g : Graph} {x : Nat} {b : Bool} (live : x ∈ g.1) (got : attempt (g,x) = some b) :
    b = true ↔ Colourable g 3 := by
  change (if shape (inspect (g,x)) then solvePrepared (prepare (inspect (g,x))) else none) = some b at got
  split at got
  · rename_i good
    exact (solve_prepared_exact got).trans (boundary_exact live good).symm
  · contradiction

theorem attempt_preserves {q : Graph × Nat} {b : Bool} (before : RowValues.attempt q = some b) :
    attempt q = some b := by
  by_cases ready : shape (inspect q) = true
  · exact (ite_eq_left ready).trans (solve_prepared_preserves ((ite_eq_left ready).symm.trans before))
  · simp [RowValues.attempt,ready] at before

theorem answer_graph_exact {g : Graph} {b : Bool} (got : answerGraph g = some b) : b = true ↔ Colourable g 3 := by
  obtain ⟨_,live,hit⟩ := List.exists_of_findSome?_eq_some got
  exact attempt_exact live hit

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact RowValues.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : RowValues.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (RowValues.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev V := encNames
private abbrev W := encList V
private abbrev X := encSystem
private abbrev Y := encEqn
private abbrev J := encChoice
private abbrev Js := encChoices
private abbrev S := encState
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev D := encOption B
private abbrev H := encNetwork
private abbrev P := encPair (encPair H (encPair V V)) encOracle
private abbrev K := encPair P V
private abbrev A := encPair H N
private abbrev I := encPair J U

set_option maxHeartbeats 1300000

private theorem selector_poly :
    ComputableInPolyTime (fun p : Supports × Nat => selector p.1 p.2) (encPair W U) N := by
  let size := (length_list V).comp (fst W U)
  let index := unary_to_binary.comp (unary_add' size (snd W U))
  exact (binary_add' (binary_mul' (const 2) index) (const 1)).of_enc_eq (fun _ => rfl)

private theorem block_poly :
    ComputableInPolyTime (fun p : Supports × (Choices × Nat) => block p.1 p.2) (encPair W I) C := by
  let Q := encPair W I
  let input := fst Q Y
  let idSlot := selector_poly.comp (input.fst'.prod input.snd'.snd')
  let val := value_literal_poly.comp (input.fst'.prod (snd Q Y))
  let left := cons' (idSlot.prod (const (encOut := B) false)) (cons' val (const []))
  let right := cons' (idSlot.prod (const (encOut := B) true)) (cons' val (const []))
  let a := mapWithInput (f := fun (p : Supports × (Choices × Nat)) e => branch p.1 p.2.2 false e)
    (snd W I).fst'.fst' left
  let b := mapWithInput (f := fun (p : Supports × (Choices × Nat)) e => branch p.1 p.2.2 true e)
    (snd W I).fst'.snd' right
  exact listAppend' a b

private theorem clauses_poly :
    ComputableInPolyTime (fun p : Supports × ChoicesList => clauses p.1 p.2) (encPair W Js) C :=
  flatMapWithInput (f := fun (p : Supports × ChoicesList) q => block p.1 q)
    ((zipIdx J).comp (snd W Js))
    (block_poly.comp ((fst (encPair W Js) I).fst'.prod (snd (encPair W Js) I)))

private theorem equations_poly :
    ComputableInPolyTime (fun p : Supports × Equations => equations p.1 p.2) (encPair W X) X := by
  let liftGuard := (map rename_poly).comp (snd W X)
  let links := mapWithInput (f := fun (ss : Supports) vs => link ss vs) (id' (encIn := W)) link_poly
  exact listAppend' liftGuard (links.comp (fst W X))

theorem compile_poly : ComputableInPolyTime compile S (encPair X C) := by
  let shared := supports_poly.comp (snd X Js)
  exact (equations_poly.comp (shared.prod (fst X Js))).prod
    (clauses_poly.comp (shared.prod (snd X Js)))

theorem primary_poly : ComputableInPolyTime primary S D := by
  let mixed := AffineFrameRankOne.solveState_poly.comp compile_poly
  exact (optionElimWithInput (body := fun (_ : State) b => some b) Contextual.decide_state_poly mixed
      ((optionSome B).comp (snd S B))).of_enc_eq
    (fun s => by cases found : Contextual.decideState s <;> simp [primary,found])

theorem solve_state_poly : ComputableInPolyTime solveState S D := by
  exact (optionElimWithInput (body := fun (_ : State) b => some b) primary_poly RowValues.solve_state_poly
      ((optionSome B).comp (snd S B))).of_enc_eq
    (fun s => by cases found : primary s <;> simp [solveState,found])

theorem solve_board_poly : ComputableInPolyTime solveBoard Js D :=
  solve_state_poly.comp close_poly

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
    (RowValues.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors
