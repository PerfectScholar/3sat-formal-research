import ResidualColourPairRigidAffineDecision
import ResidualColourPairRigidForestNative
import ResidualAffineWidthTwoNative

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Erase (Pattern inspect)
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn encSystem)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (encOracle)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev B := encBool
private abbrev N := encName
private abbrev V := encNames
private abbrev Vs := encList V
private abbrev Es := encEdges
private abbrev H := encNetwork
private abbrev T := encPair H (encPair V V)
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev P := encPair T O
private abbrev A := encPair H N
private abbrev K := encPair P V
private abbrev Q := encPair K V
private abbrev I := encPair Q N
private abbrev D := encOption B
private abbrev X := encSystem
private abbrev Y := encEqn
private abbrev J := encPair X X
private abbrev L := encOption X
private abbrev Ls := encList L

set_option maxHeartbeats 1000000

private theorem zero_row_poly : ComputableInPolyTime Parallels.zeroRow Y Y :=
  encAffineEquation_mk_polyTime N (encAffineEquation_vars_polyTime N id') (const (encOut := B) false)

private theorem entails_poly :
    ComputableInPolyTime (fun q : Equations × Equations => Parallels.entails q.1 q.2) J B :=
  allWithInput (test := fun (q : Equations × Equations) r => AffineWidthTwo.implies (q.1,r))
    (snd X X) (AffineWidthTwo.implies_poly.comp ((fst J Y).fst'.prod (snd J Y)))

theorem parallel_poly :
    ComputableInPolyTime (fun q : Equations × Equations => Parallels.parallel q.1 q.2) J B := by
  let dir := map zero_row_poly
  let f := dir.comp (fst X X)
  let g := dir.comp (snd X X)
  exact bool_and' (entails_poly.comp (f.prod g)) (entails_poly.comp (g.prod f))

private theorem right_rhs_poly :
    ComputableInPolyTime (fun q : Equations × Eqn => Parallels.rightRhs q.1 q.2) (encPair X Y) B :=
  bool_not.comp (AffineWidthTwo.implies_poly.comp ((fst X Y).prod (zero_row_poly.comp (snd X Y))))

private theorem changes_poly :
    ComputableInPolyTime (fun q : Equations × Eqn => Parallels.changes q.1 q.2) (encPair X Y) B :=
  bool_not.comp (beq (encAffineEquation_rhs_polyTime N (snd X Y)) right_rhs_poly)

private theorem combine_row_poly :
    ComputableInPolyTime (fun q : (Equations × Eqn) × Eqn => Parallels.combineRow q.1.1 q.1.2 q.2)
      (encPair (encPair X Y) Y) Y := by
  let input := fst (encPair X Y) Y
  let row := snd (encPair X Y) Y
  let pivot := input.snd'
  let update := changes_poly.comp (input.fst'.prod row)
  let names := listAppend' (encAffineEquation_vars_polyTime N row) (encAffineEquation_vars_polyTime N pivot)
  let rhs := bool_xor.comp ((encAffineEquation_rhs_polyTime N row).prod (encAffineEquation_rhs_polyTime N pivot))
  exact (update.ite (encAffineEquation_mk_polyTime N names rhs) row).of_enc_eq (fun q => by
    simp only [Parallels.combineRow,Bool.add_eq_xor,Function.comp_apply])

attribute [local irreducible] Parallels.combineRow in
private theorem raw_join_poly :
    ComputableInPolyTime (fun q : Equations × Equations => Parallels.rawJoin q.1 q.2) J X := by
  let test := changes_poly.comp ((fst J Y).snd'.prod (snd J Y))
  let first := findWithInput (test := fun (q : Equations × Equations) e => Parallels.changes q.2 e)
    (fst X X) test
  let args := fst (encPair J Y) Y
  let input := (args.fst'.snd'.prod args.snd').prod (snd (encPair J Y) Y)
  let row := combine_row_poly.comp input
  let body := mapWithInput (f := fun (q : (Equations × Equations) × Eqn) e =>
    Parallels.combineRow q.1.2 q.2 e) (fst J Y).fst' row
  exact (optionElimWithInput (body := fun q p => q.1.map (Parallels.combineRow q.2 p))
    first (fst X X) body).of_enc_eq (fun q => by
      simp only [Parallels.rawJoin]
      cases q.1.find? (Parallels.changes q.2) <;> rfl)

theorem join_poly : ComputableInPolyTime (fun q : Equations × Equations => Parallels.join q.1 q.2) J X :=
  (PhaseJoin.AffineRows.normalize_poly.comp (PhaseJoin.AffineRows.labels_poly.prod (id' (encIn := X)))).comp raw_join_poly

theorem fuse_poly : ComputableInPolyTime (fun q : Equations × Equations => fuse q.1 q.2) J L := by
  let f := fst X X
  let g := snd X X
  let keepF := (optionSome X).comp f
  let keepG := (optionSome X).comp g
  let liveF := XORSAT.computableInPolyTime_solve.comp f
  let liveG := XORSAT.computableInPolyTime_solve.comp g
  let reverse := entails_poly.comp (g.prod f)
  let joined := parallel_poly.ite ((optionSome X).comp join_poly) (const (encOut := L) none)
  exact liveF.ite (liveG.ite (entails_poly.ite keepG (reverse.ite keepF joined)) keepF) keepG

theorem export_poly : ComputableInPolyTime (fun q : Equations × List Nat => exportRows q.1 q.2) (encPair X V) X := by
  let t := encPair X V
  let rows := fst X V
  let shown := (fst t N).snd'
  let selected := filterWithInput (test := fun (q : Equations × List Nat) v => !q.2.contains v)
    (PhaseJoin.AffineRows.labels_poly.comp rows) (bool_not.comp (contains shown (snd t N)))
  exact PhaseJoin.AffineRows.project_poly.comp (rows.prod selected)

theorem phase_poly (b : Bool) :
    ComputableInPolyTime (fun q : Packet × Nat => phase q.1 q.2 b) I X := by
  let q := fst Q N
  let p := q.fst'.fst'
  let args := p.snd'.prod (snd Q N)
  let admitted := (possible_poly b).comp args
  let candidateAt := (candidate_poly b).comp ((args.comp (fst I N)).prod (snd I N))
  let off := filterWithInput (test := fun (d : Packet × Nat) v =>
    !(candidate d.1.1.1.2 d.2 b v)) q.snd' (bool_not.comp candidateAt)
  let signs := Feedback.system_poly.comp (p.fst'.prod off)
  let project := export_poly.comp (signs.prod q.fst'.snd')
  exact admitted.ite project (const (encOut := X) impossible)

theorem summarize_poly : ComputableInPolyTime summarize Q L := by
  let p := (fst K V).fst'
  let args := (p.fst'.prod (snd K V)).prod p.snd'
  let x := pick_poly.comp args
  let merge := fuse_poly.comp ((phase_poly false).prod (phase_poly true))
  exact (optionElimWithInput (body := phases) x (const (encOut := L) none) merge).of_enc_eq
    (fun q => by
      simp only [Function.comp_apply,summarize]
      cases pick (q.1.1.1,q.2) q.1.1.2 <;> rfl)

private theorem board_poly : ComputableInPolyTime board P Vs := by
  let args := (id' (encIn := P)).prod seams_poly
  exact (board_with_poly.comp args).of_enc_eq (fun _ => rfl)

theorem summaries_poly : ComputableInPolyTime summaries K Ls :=
  mapWithInput (f := fun c ns => summarize (c,ns)) (board_poly.comp (fst P V)) summarize_poly

theorem aggregate_poly : ComputableInPolyTime aggregate Ls L := by
  let xs := id' (encIn := Ls)
  let v := snd Ls L
  let all := allWithInput (test := fun (_ : List (Option Equations)) v => v.isSome) xs (optionIsSome v)
  let value := optionGetDWithInput (id' (encIn := L)) (const (encOut := X) [])
  let flat := (flatten Y).comp (map value)
  exact all.ite ((optionSome X).comp flat) (const (encOut := L) none)

theorem solve_prepared_poly : ComputableInPolyTime solvePrepared P D := by
  let input := (id' (encIn := P)).prod rigid_poly
  let rows := aggregate_poly.comp summaries_poly
  let decide := optionMapWithInput (f := fun (_ : Context) F => XORSAT.solve F)
    rows (XORSAT.computableInPolyTime_solve.comp (snd K X))
  let full := (fst P V).snd'.fst'.ite (const (encOut := D) (some false)) decide
  exact (full.comp input).of_enc_eq (fun _ => rfl)

theorem attempt_poly : ComputableInPolyTime attempt A D :=
  (shape_poly.ite (solve_prepared_poly.comp prepare_poly) (const (encOut := D) none)).comp Erase.inspect_poly

theorem answer_graph_poly : ComputableInPolyTime answerGraph H D :=
  findSome_poly (offer := fun g v => attempt (g,v)) (fst V Es) attempt_poly

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => Forest.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact Forest.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : Forest.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (Forest.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (Forest.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine
