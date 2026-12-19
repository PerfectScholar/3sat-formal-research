import ResidualColourPairRigidRowValues
import ResidualColourPairRigidContextNative
import ResidualAffineWidthTwoStructure

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open AffineRows (Eqn Equations encEqn encSystem)
open Erase (Pattern inspect)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (encOracle conflict_exact)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

theorem binary_ready (s : State) :
    (AffineBinaryAbsorption.solveBinary (compile s)).isSome = true ↔
      ∃ g,AffineWidthTwo.Narrow g ∧ AffineWidthTwo.Equivalent (image s) g := by
  have width : (compile s).2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr fun r used => decide_eq_true
      (clauses_width (supports s.2) s.2 r used)
  rw [← AffineWidthTwo.replace_complete]
  change (if (compile s).2.all AffineBinaryAbsorption.binary then
    (AffineWidthTwo.replace (image s)).map _ else none).isSome = true ↔ _
  simp [width]

theorem solve_board_total_of_binary {qs : ChoicesList}
    (ready : ∃ g,AffineWidthTwo.Narrow g ∧ AffineWidthTwo.Equivalent (image (close qs)) g) :
    (solveBoard qs).isSome = true := by
  have hit := (binary_ready (close qs)).mpr ready
  cases old : decideState (close qs) <;> simp [solveBoard,solveState,old,hit]

def solveWith (c : Context) : Option Bool :=
  if c.1.2.1 then some false else (Contextual.program c).bind solveBoard

def solvePrepared (s : Prepared) : Option Bool := solveWith (s,rigid s)

def attempt (q : Graph × Nat) : Option Bool :=
  let p := inspect q
  if shape p then solvePrepared (prepare p) else none

def answerGraph (g : Graph) : Option Bool := g.1.findSome? fun x => attempt (g,x)

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => Contextual.solveCNF cap f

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

theorem solve_prepared_preserves {s : Prepared} {b : Bool} (before : Contextual.solvePrepared s = some b) :
    solvePrepared s = some b := by
  by_cases bad : s.2.1 = true
  · simpa only [Contextual.solvePrepared,Contextual.solveWith,solvePrepared,solveWith,bad,ite_true] using before
  · cases program : Contextual.program (s,rigid s) with
    | none => simp [Contextual.solvePrepared,Contextual.solveWith,bad,program] at before
    | some qs =>
      have known : Contextual.solveBoard qs = some b := by
        simpa [Contextual.solvePrepared,Contextual.solveWith,bad,program] using before
      simpa [solvePrepared,solveWith,bad,program] using solve_board_preserves known

theorem attempt_exact {g : Graph} {x : Nat} {b : Bool} (live : x ∈ g.1) (got : attempt (g,x) = some b) :
    b = true ↔ Colourable g 3 := by
  change (if shape (inspect (g,x)) then solvePrepared (prepare (inspect (g,x))) else none) = some b at got
  split at got
  · rename_i good
    exact (solve_prepared_exact got).trans (boundary_exact live good).symm
  · contradiction

theorem attempt_preserves {q : Graph × Nat} {b : Bool} (before : Contextual.attempt q = some b) :
    attempt q = some b := by
  by_cases ready : shape (inspect q) = true
  · exact (ite_eq_left ready).trans (solve_prepared_preserves ((ite_eq_left ready).symm.trans before))
  · simp [Contextual.attempt,ready] at before

theorem answer_graph_exact {g : Graph} {b : Bool} (got : answerGraph g = some b) : b = true ↔ Colourable g 3 := by
  obtain ⟨_,live,hit⟩ := List.exists_of_findSome?_eq_some got
  exact attempt_exact live hit

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact Contextual.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : Contextual.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (Contextual.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

private abbrev B := encBool
private abbrev N := encNat
private abbrev V := encNames
private abbrev W := encList V
private abbrev X := encSystem
private abbrev Y := encEqn
private abbrev J := encChoice
private abbrev Js := encChoices
private abbrev S := encState
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := encOption B
private abbrev H := encNetwork
private abbrev P := encPair (encPair H (encPair V V)) encOracle
private abbrev K := encPair P V
private abbrev A := encPair H N

set_option maxHeartbeats 1300000

theorem supports_poly : ComputableInPolyTime supports Js W :=
  (map (encAffineEquation_vars_polyTime N (id' (encIn := Y)))).comp pool_poly

private theorem original_poly : ComputableInPolyTime original N N :=
  binary_mul' (const 2) id'

private theorem query_poly : ComputableInPolyTime (fun p : Supports × List Nat => query p.1 p.2)
    (encPair W V) N := by
  have i : ComputableInPolyTime (fun p : Supports × List Nat => p.1.idxOf p.2) (encPair W V) N := by
    refine (unary_to_binary.comp (idxOfWithInput (fst W V) (snd W V))).of_enc_eq
      (fun p => congrArg encNat ?_)
    simp only [Function.comp_apply,List.idxOf]
    congr 1
    funext vs
    exact Bool.eq_iff_iff.mpr (by simp)
  exact binary_add' (binary_mul' (const 2) i) (const 1)

theorem rename_poly : ComputableInPolyTime rename Y Y := by
  let vs := encAffineEquation_vars_polyTime N (id' (encIn := Y))
  exact encAffineEquation_mk_polyTime N ((map original_poly).comp vs)
    (encAffineEquation_rhs_polyTime N id')

theorem link_poly : ComputableInPolyTime (fun p : Supports × List Nat => link p.1 p.2)
    (encPair W V) Y := by
  let lifted := (map original_poly).comp (snd W V)
  let singleton := cons' query_poly (const (encOut := V) [])
  exact encAffineEquation_mk_polyTime N (listAppend' lifted singleton) (const false)

theorem value_literal_poly :
    ComputableInPolyTime (fun p : Supports × Eqn => valueLiteral p.1 p.2) (encPair W Y) L :=
  (query_poly.comp ((fst W Y).prod (encAffineEquation_vars_polyTime N (snd W Y)))).prod
    (encAffineEquation_rhs_polyTime N (snd W Y))

private theorem pair_clauses_poly :
    ComputableInPolyTime (fun p : Supports × Choices => pairClauses p.1 p.2) (encPair W J) C := by
  let F := encPair W J
  let first := (fst F Y).fst'.prod (snd F Y)
  let row := encPair (encPair F Y) Y
  let a := value_literal_poly.comp (first.comp (fst (encPair F Y) Y))
  let b := value_literal_poly.comp (((fst (encPair F Y) Y).fst').fst'.prod (snd (encPair F Y) Y))
  have clause : ComputableInPolyTime
      (fun p : ((Supports × Choices) × Eqn) × Eqn =>
        [valueLiteral p.1.1.1 p.1.2,valueLiteral p.1.1.1 p.2]) row R :=
    cons' a (cons' b (const []))
  let rows := mapWithInput
    (f := fun (p : (Supports × Choices) × Eqn) f => [valueLiteral p.1.1 p.2,valueLiteral p.1.1 f])
    (fst F Y).snd'.snd' clause
  exact flatMapWithInput
    (f := fun (p : Supports × Choices) e => p.2.2.map (fun f => [valueLiteral p.1 e,valueLiteral p.1 f]))
    (snd W J).fst' rows

private theorem clauses_poly :
    ComputableInPolyTime (fun p : Supports × ChoicesList => clauses p.1 p.2) (encPair W Js) C :=
  flatMapWithInput (f := fun (p : Supports × ChoicesList) q => pairClauses p.1 q) (snd W Js)
    (pair_clauses_poly.comp ((fst (encPair W Js) J).fst'.prod (snd (encPair W Js) J)))

theorem compile_poly : ComputableInPolyTime compile S (encPair X C) := by
  let shared := supports_poly.comp (snd X Js)
  let args := (id' (encIn := S)).prod shared
  let F := encPair S W
  let liftGuard := (map rename_poly).comp (fst S W).fst'
  let links := mapWithInput (f := fun (ss : Supports) vs => link ss vs) (id' (encIn := W)) link_poly
  let eqns := listAppend' liftGuard (links.comp (snd S W))
  let regular := clauses_poly.comp ((snd S W).prod (fst S W).snd')
  exact (eqns.prod regular).comp args

theorem solve_state_poly : ComputableInPolyTime solveState S D := by
  let existing := Contextual.decide_state_poly
  let mixed := AffineBinaryAbsorption.solveBinary_poly.comp compile_poly
  exact (optionElimWithInput (body := fun (_ : State) b => some b) existing mixed
      ((optionSome B).comp (snd S B))).of_enc_eq
    (fun s => by cases found : Contextual.decideState s <;> simp [solveState,found])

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
    (Contextual.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues
