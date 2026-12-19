import ResidualColourPairRigidSelectorOwnership
import ResidualColourPairRigidRowSelectorsNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNative

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (Eqn Equations encEqn encSystem)
open Erase (Pattern inspect)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (encOracle conflict_exact)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

namespace Zones
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (sites_poly attempt_poly)
end Zones

def solveWith (c : Context) : Option Bool :=
  if c.1.2.1 then some false else (Contextual.program c).bind solveBoard

def solvePrepared (s : Prepared) : Option Bool := solveWith (s,rigid s)

def attempt (q : Graph × Nat) : Option Bool :=
  let p := inspect q
  if shape p then solvePrepared (prepare p) else none

def answerGraph (g : Graph) : Option Bool := g.1.findSome? fun x => attempt (g,x)

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => Selectors.solveCNF cap f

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

theorem solve_prepared_preserves {s : Prepared} {b : Bool} (before : Selectors.solvePrepared s = some b) :
    solvePrepared s = some b := by
  by_cases bad : s.2.1 = true
  · simpa only [Selectors.solvePrepared,Selectors.solveWith,solvePrepared,solveWith,bad,ite_true] using before
  · cases program : Contextual.program (s,rigid s) with
    | none => simp [Selectors.solvePrepared,Selectors.solveWith,bad,program] at before
    | some qs =>
      have known : Selectors.solveBoard qs = some b := by
        simpa [Selectors.solvePrepared,Selectors.solveWith,bad,program] using before
      simpa [solvePrepared,solveWith,bad,program] using solve_board_preserves known

theorem attempt_exact {g : Graph} {x : Nat} {b : Bool} (live : x ∈ g.1) (got : attempt (g,x) = some b) :
    b = true ↔ Colourable g 3 := by
  change (if shape (inspect (g,x)) then solvePrepared (prepare (inspect (g,x))) else none) = some b at got
  split at got
  · rename_i good
    exact (solve_prepared_exact got).trans (boundary_exact live good).symm
  · contradiction

theorem attempt_preserves {q : Graph × Nat} {b : Bool} (before : Selectors.attempt q = some b) :
    attempt q = some b := by
  by_cases ready : shape (inspect q) = true
  · exact (ite_eq_left ready).trans (solve_prepared_preserves ((ite_eq_left ready).symm.trans before))
  · simp [Selectors.attempt,ready] at before

theorem answer_graph_exact {g : Graph} {b : Bool} (got : answerGraph g = some b) : b = true ↔ Colourable g 3 := by
  obtain ⟨_,live,hit⟩ := List.exists_of_findSome?_eq_some got
  exact attempt_exact live hit

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact Selectors.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : Selectors.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (Selectors.solve_cnf_exact previous).symm)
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
private abbrev C := encCNF
private abbrev D := encOption B
private abbrev H := encNetwork
private abbrev P := encPair (encPair H (encPair V V)) encOracle
private abbrev K := encPair P V
private abbrev A := encPair H N
private abbrev I := encPair J U
private abbrev T := encPair W W
private abbrev M := encPair X C

set_option maxHeartbeats 1300000

private theorem ports_poly :
    ComputableInPolyTime (fun p : Supports × Choices => ports p.1 p.2) (encPair W J) V := by
  let rows := listAppend' (snd W J).fst' (snd W J).snd'
  let args := (fst (encPair W J) Y).fst'.prod (snd (encPair W J) Y)
  have port : ComputableInPolyTime (fun p : (Supports × Choices) × Eqn => query p.1.1 p.2.vars)
      (encPair (encPair W J) Y) N :=
    (value_literal_poly.fst'.comp args).of_enc_eq (fun _ => rfl)
  exact mapWithInput (f := fun (p : Supports × Choices) e => query p.1 e.vars)
    rows port

private theorem owns_poly :
    ComputableInPolyTime (fun p : List Names × Names => owns p.1 p.2) (encPair W V) B := by
  let sub := encPair V V
  let q := fst sub N
  have covered : ComputableInPolyTime (fun (p : Names × Names) => p.2.all p.1.contains) sub B :=
    allWithInput (test := fun (p : Names × Names) k => p.1.contains k)
      (snd V V) (contains q.fst' (snd sub N))
  let F := encPair W V
  have test : ComputableInPolyTime (fun p : (List Names × Names) × Names => p.1.2.all p.2.contains)
      (encPair F V) B :=
    (covered.comp ((snd F V).prod (fst F V).snd')).of_enc_eq (fun _ => rfl)
  let any := anyWithInput (test := fun (p : List Names × Names) scope => p.2.all scope.contains)
    (fst W V) test
  exact bool_and' (bool_not.comp ((listIsEmpty' N).comp (snd W V))) any

private theorem label_poly :
    ComputableInPolyTime (fun p : Supports × Nat => selector p.1 p.2) (encPair W U) N := by
  let index := unary_to_binary.comp (unary_add' ((length_list V).comp (fst W U)) (snd W U))
  exact (binary_add' (binary_mul' (const 2) index) (const 1)).of_enc_eq (fun _ => rfl)

private theorem attachment_poly :
    ComputableInPolyTime (fun p : Header × Indexed => attachment p.1 p.2) (encPair T I) X := by
  let hdr := fst T I
  let packet := snd T I
  let ps := ports_poly.comp (hdr.fst'.prod packet.fst')
  let good := owns_poly.comp (hdr.snd'.prod ps)
  let v := label_poly.comp (hdr.fst'.prod packet.snd')
  let w := (headD (encA := N) (encL := V) 0).comp ps
  let row := encAffineEquation_mk_polyTime N (cons' v (cons' v (cons' w (cons' w (const []))))) (const false)
  exact good.ite (cons' row (const [])) (const [])

private theorem attachments_poly :
    ComputableInPolyTime (fun p : Header × ChoicesList => attachments p.1 p.2) (encPair T Js) X :=
  flatMapWithInput (f := fun (p : Header × ChoicesList) q => attachment p.1 q)
    ((zipIdx J).comp (snd T Js))
    (attachment_poly.comp ((fst (encPair T Js) I).fst'.prod (snd (encPair T Js) I)))

theorem localize_poly : ComputableInPolyTime localize S M := by
  let data := (id' (encIn := S)).prod Selectors.compile_poly
  let built := snd S M
  let raw := fst S M
  let hdr := (supports_poly.comp raw.snd').prod (Zones.sites_poly.comp built.fst')
  let extend := attachments_poly.comp (hdr.prod raw.snd')
  exact ((listAppend' built.fst' extend).prod built.snd').comp data

theorem primary_poly : ComputableInPolyTime primary S D :=
  (Zones.attempt_poly 1 4).comp localize_poly

theorem solve_state_poly : ComputableInPolyTime solveState S D :=
  BinaryTorsoPath.Mixed.orElse_poly Selectors.primary_poly
    (BinaryTorsoPath.Mixed.orElse_poly primary_poly RowValues.solve_state_poly)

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
    (Selectors.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership
